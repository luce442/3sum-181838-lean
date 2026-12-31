/-
  Exact row numbering for two arrays of length n and 2n targets.
  The last target is a dummy. No source pair can attain its index.
-/
import Submission.MinPlusLocal.MinPlusCore
import Submission.Boost.DetectMeasure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped Classical
open Finset
namespace MinPlusLayout

abbrev Slot (n : ℕ) := Fin (4*n)
abbrev Pair (n : ℕ) := Slot n × Slot n
abbrev Values (n : ℕ) := Slot n → ℤ

def index (i : ℕ) := if i%4 < 2 then i/4 else 2*(i/4)+i%4-2
def isTarget (i : ℕ) : Prop := 2 ≤ i%4

def role (k i j : ℕ) : Prop := i%4 = 0 ∧ j%4 = 1 ∧ isTarget k

variable {n : ℕ}

def left (i : Fin n) : Slot n := ⟨4*i.val,by omega⟩
def right (i : Fin n) : Slot n := ⟨4*i.val+1,by omega⟩
def target (i : Fin (2*n)) : Slot n := ⟨4*(i.val/2)+2+i.val%2,by omega⟩

theorem index_left (i : Fin n) : index (left i).val = i.val := by
  unfold index left
  simp only
  split <;> omega

theorem index_right (i : Fin n) : index (right i).val = i.val := by
  unfold index right
  simp only
  split <;> omega

theorem index_target (k : Fin (2*n)) : index (target k).val = k.val := by
  unfold index target
  simp only
  split <;> omega

theorem target_ok (k : Fin (2*n)) : isTarget (target k).val := by
  unfold isTarget target
  simp only
  omega

def raw (n : ℕ) (A B T : ℕ → ℤ) : Values n := fun i =>
  if i.val%4 = 0 then A (index i.val) else
    if i.val%4 = 1 then B (index i.val) else T (index i.val)

theorem raw_left (A B T : ℕ → ℤ) (i : Fin n) : raw n A B T (left i) = A i.val := by
  have hi : (left i).val % 4 = 0 := by change (4*i.val)%4 = 0; omega
  simp [raw,hi,index_left]

theorem raw_right (A B T : ℕ → ℤ) (i : Fin n) : raw n A B T (right i) = B i.val := by
  have hi : (right i).val % 4 = 1 := by change (4*i.val+1)%4 = 1; omega
  simp [raw,hi,index_right]

theorem raw_target (A B T : ℕ → ℤ) (k : Fin (2*n)) :
    raw n A B T (target k) = T k.val := by
  have h := target_ok k
  unfold isTarget at h
  simp [raw,index_target,show (target k).val%4 ≠ 0 by omega,
    show (target k).val%4 ≠ 1 by omega]

def key (x : Values n) (i : Slot n) : ℤ := ((2*n : ℕ) : ℤ) * x i + index i.val

def signed (x : Values n) (i : Slot n) : ℤ :=
  if isTarget i.val then -key x i else key x i

/-- The sign bit distinguishes target columns in the single-list interface.
    Index injectivity is only needed within a role. -/
theorem same_role (x : Values n) (i j : Slot n)
    (h : (i.val%4 = 0 ∧ j.val%4 = 0) ∨ (i.val%4 = 1 ∧ j.val%4 = 1) ∨
      (isTarget i.val ∧ isTarget j.val))
    (eq : signed x i = signed x j) : i = j := by
  have hk : key x i = key x j := by
    unfold signed isTarget at eq
    unfold isTarget at h
    split_ifs at eq <;> omega
  have rng (a : Slot n) : index a.val < 2*n := by
    unfold index
    split <;> omega
  have ri := rng i
  have rj := rng j
  have hh := MinPlusCore.keys (x i) 0 (x j) (index i.val) 0 (index j.val) (2*n : ℕ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have ieq := (hh.mp (by simpa [key] using hk)).1
  apply Fin.ext
  unfold index at ieq
  unfold isTarget at h
  split_ifs at ieq <;> omega

def matchAt (x : Values n) (k : Slot n) (r : Pair n) : Prop :=
  role k.val r.1.val r.2.val ∧ index r.1.val + index r.2.val = index k.val ∧
    x r.1 + x r.2 = x k

def count (x : Values n) (k : Slot n) : ℤ :=
  ∑ r : Pair n, if matchAt x k r then 1 else 0

theorem signed_iff (x : Values n) (k : Slot n) (r : Pair n) :
    (role k.val r.1.val r.2.val ∧ signed x r.1 + signed x r.2 + signed x k = 0) ↔
      matchAt x k r := by
  unfold matchAt
  apply and_congr_right
  rintro ⟨hl,hr,hk⟩
  have l : ¬isTarget r.1.val := by unfold isTarget; omega
  have h : ¬isTarget r.2.val := by unfold isTarget; omega
  have i : index r.1.val < n := by unfold index; split <;> omega
  have j : index r.2.val < n := by unfold index; split <;> omega
  have z : index k.val < 2*n := by unfold index; split <;> omega
  have hh := MinPlusCore.keys (x r.1) (x r.2) (x k)
    (index r.1.val) (index r.2.val) (index k.val) (2*n : ℕ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [signed,if_neg l,if_neg h,if_pos hk,key]
  omega

theorem count_eq (x : Values n) (k : Slot n) :
    count x k = ((univ.filter (matchAt x k)).card : ℤ) := by
  simp [count]

def matching (n : ℕ) (A B T : ℕ → ℤ) (k : ℕ) :=
  (univ : Finset (Fin n × Fin n)).filter fun r =>
    r.1.val + r.2.val = k ∧ A r.1.val + B r.2.val = T k

theorem transfer (A B T : ℕ → ℤ) (k : Fin (2*n)) :
    count (raw n A B T) (target k) = ((matching n A B T k.val).card : ℤ) := by
  rw [count_eq]
  apply congrArg Int.ofNat
  symm
  let f := fun r : Fin n × Fin n => (left r.1, right r.2)
  have iffPair (a b : Fin n) :
      matchAt (raw n A B T) (target k) (f (a,b)) ↔
        a.val+b.val=k.val ∧ A a.val+B b.val=T k.val := by
    have hl : (left a).val % 4 = 0 := by change (4*a.val)%4 = 0; omega
    have hr : (right b).val % 4 = 1 := by change (4*b.val+1)%4 = 1; omega
    simp [matchAt,role,f,hl,hr,target_ok,index_left,index_right,index_target,
      raw_left,raw_right,raw_target]
  apply card_bij (fun r _ => f r)
  · rintro ⟨a,b⟩ h
    exact mem_filter.mpr ⟨mem_univ _,(iffPair a b).mpr (mem_filter.mp h).2⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    have h1 : left a = left c := congrArg Prod.fst he
    have h2 : right b = right d := congrArg Prod.snd he
    have h3 := congrArg (fun i : Slot n => index i.val) h1
    have h4 := congrArg (fun i : Slot n => index i.val) h2
    simp only [index_left,index_right] at h3 h4
    exact Prod.ext (Fin.ext h3) (Fin.ext h4)
  · rintro ⟨i,j⟩ h
    have hit := (mem_filter.mp h).2
    have hl : i.val%4 = 0 := hit.1.1
    have hr : j.val%4 = 1 := hit.1.2.1
    let a : Fin n := ⟨i.val/4,by omega⟩
    let b : Fin n := ⟨j.val/4,by omega⟩
    have he : f (a,b) = (i,j) := by
      apply Prod.ext
      · apply Fin.ext
        change 4*(i.val/4) = i.val
        omega
      · apply Fin.ext
        change 4*(j.val/4)+1 = j.val
        omega
    refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,(iffPair a b).mp ?_⟩,he⟩
    rw [he]
    exact hit

theorem padding (x : Values n) (k : Fin (2*n)) (endpos : k.val + 1 = 2*n) :
    count x (target k) = 0 := by
  have miss (r : Pair n) : ¬matchAt x (target k) r := by
    rintro ⟨⟨hl,hr,_⟩,eq,_⟩
    rw [index_target] at eq
    unfold index at eq
    split_ifs at eq <;> omega
  simp [count,miss]

end MinPlusLayout
#print axioms MinPlusLayout.same_role
#print axioms MinPlusLayout.signed_iff
#print axioms MinPlusLayout.transfer
#print axioms MinPlusLayout.padding
