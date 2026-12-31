/-
  The whole bit-refinement loop with a simultaneous query array.
  The two probes at each step may be computed together. The second need
  only be trusted where the first found no match.
-/
import Submission.MinPlusLocal.Layout
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical
open Finset MinPlusCore MinPlusLayout
namespace MinPlusScaling

variable {n : ℕ}

def gate (x t : Values n) : Values n := fun z => if isTarget z.val then t z else x z
def aAt (x : Values n) (i : ℕ) := if h : i < n then x (left ⟨i,h⟩) else 0
def bAt (x : Values n) (i : ℕ) := if h : i < n then x (right ⟨i,h⟩) else 0

theorem gate_raw (x : Values n) (c : ℤ) :
    gate x (fun _ => c) = raw n (aAt x) (bAt x) (fun _ => c) := by
  funext z
  by_cases hl : z.val%4 = 0
  · have hn : index z.val < n := by unfold index; split <;> omega
    have h : left (n := n) ⟨index z.val,hn⟩ = z := by
      apply Fin.ext
      change 4*index z.val = z.val
      unfold index
      split <;> omega
    simp [gate,raw,aAt,hl,hn,h,isTarget]
  by_cases hr : z.val%4 = 1
  · have hn : index z.val < n := by unfold index; split <;> omega
    have h : right (n := n) ⟨index z.val,hn⟩ = z := by
      apply Fin.ext
      change 4*index z.val+1 = z.val
      unfold index
      split <;> omega
    simp [gate,raw,bAt,hr,hn,h,isTarget]
  · have hz : isTarget z.val := by unfold isTarget; omega
    simp [gate,raw,hz,hl,hr]

theorem gate_local (x t : Values n) (z : Slot n) :
    MinPlusLayout.count (gate x t) z =
      MinPlusLayout.count (gate x (fun _ => t z)) z := by
  apply sum_congr rfl
  intro r _
  by_cases hr : role z.val r.1.val r.2.val
  · have l : ¬isTarget r.1.val := by have := hr.1; unfold isTarget; omega
    have h : ¬isTarget r.2.val := by have := hr.2.1; unfold isTarget; omega
    simp [matchAt,gate,l,h,hr.2.2]
  · simp [matchAt,hr]

def Diag (k : Fin (2*n)) := {r : Fin n × Fin n // r.1.val + r.2.val = k.val}

theorem present (k : Fin (2*n)) (hk : k.val+1 < 2*n) : Nonempty (Diag k) := by
  by_cases h : k.val < n
  · exact ⟨⟨(⟨k.val,h⟩,⟨0,by omega⟩),Nat.add_zero _⟩⟩
  · refine ⟨⟨(⟨n-1,by omega⟩,⟨k.val-(n-1),by omega⟩),?_⟩⟩
    change n-1+(k.val-(n-1))=k.val
    omega

def score (x : Values n) (k : Fin (2*n)) (r : Diag k) : ℤ :=
  x (left r.val.1) + x (right r.val.2)

def ask (x : Values n) (z : Slot n) (c : ℤ) : Bool :=
  decide (MinPlusLayout.count (gate x (fun _ => c)) z ≠ 0)

theorem ask_iff (x : Values n) (k : Fin (2*n)) (c : ℤ) :
    ask x (target k) c = true ↔ ∃ r : Diag k, score x k r = c := by
  unfold ask
  rw [decide_eq_true_eq, gate_raw, transfer]
  have nonzero (s : Finset (Fin n × Fin n)) : (s.card : ℤ) ≠ 0 ↔ s.Nonempty := by
    simp [Finset.nonempty_iff_ne_empty]
  rw [nonzero]
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨hd,he⟩ := (mem_filter.mp h).2
    refine ⟨⟨(i,j),hd⟩,?_⟩
    simpa [score,aAt,bAt,i.isLt,j.isLt] using he
  · rintro ⟨⟨⟨i,j⟩,hd⟩,he⟩
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hd,?_⟩⟩
    simpa [score,aAt,bAt,i.isLt,j.isLt] using he

def topBits (x : Values n) (L m : ℕ) : Values n := fun i => x i / (2:ℤ)^(L-m)
def stage (x : Values n) (L m : ℕ) : Values n :=
  fun z => scanBits (fun j => ask (topBits x L (j+1)) z) m

def probe (x : Values n) (L m : ℕ) (a : ℤ) : Values n :=
  gate (topBits x L (m+1)) (fun z => 2*stage x L m z + a)

def expand (d t u : ℤ) : ℤ := if t ≠ 0 then 2*d else if u ≠ 0 then 2*d+1 else 2*d+2

theorem zero_stage (x : Values n) (L : ℕ) (z : Slot n) : stage x L 0 z = 0 := rfl

theorem step_stage (x : Values n) (L m : ℕ) (z : Slot n) :
    stage x L (m+1) z = expand (stage x L m z)
      (MinPlusLayout.count (probe x L m 0) z) (MinPlusLayout.count (probe x L m 1) z) := by
  unfold probe
  rw [gate_local,gate_local _ (fun z => 2*stage x L m z + 1)]
  unfold stage
  rw [scanBits]
  unfold refineValue expand
  refine ite_congr ?_ (fun _ => rfl) (fun _ => ite_congr ?_ (fun _ => rfl) (fun _ => rfl))
  · simp only [ask,decide_eq_true_eq,add_zero]
  · unfold ask
    exact decide_eq_true_eq

theorem stage_limit (x : Values n) (L m : ℕ) (z : Slot n) :
    0 ≤ stage x L m z ∧ stage x L m z + 2 ≤ (2:ℤ)^(m+1) := by
  induction m with
  | zero => norm_num [zero_stage]
  | succ m ih =>
    rw [step_stage, pow_succ _ (m+1)]
    unfold expand
    split_ifs <;> omega

theorem step_prefix (x : Values n) (L m : ℕ) (hm : m < L) (z : Slot n) :
    2 * topBits x L m z ≤ topBits x L (m+1) z ∧
    topBits x L (m+1) z ≤ 2 * topBits x L m z + 1 := by
  have h : topBits x L m z = topBits x L (m+1) z / 2 := by
    unfold topBits
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_succ,
      show L-(m+1)+1 = L-m by omega]
  rw [h]
  omega

theorem stage_correct (x : Values n) (L : ℕ) (bound : ∀ i, 0 ≤ x i ∧ x i < 2^L)
    (k : Fin (2*n)) (hk : k.val+1 < 2*n) :
    ∀ m ≤ L, Minimum (score (topBits x L m) k) (stage x L m (target k)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have base (i : Slot n) : topBits x L 0 i = 0 := by
      simp only [topBits,Nat.sub_zero]
      exact Int.ediv_eq_zero_of_lt (bound i).1 (bound i).2
    obtain ⟨r⟩ := present k hk
    exact ⟨fun s => by simp [score,base,zero_stage],r,by simp [score,base,zero_stage]⟩
  | succ m ih =>
    intro hm
    apply refine_correct _ _ _ (ask (topBits x L (m+1)) (target k)) (ih (by omega))
    · intro r
      have l := step_prefix x L m hm (left r.val.1)
      have h := step_prefix x L m hm (right r.val.2)
      unfold score
      omega
    · exact fun c _ => ask_iff _ _ c

theorem minimum (x : Values n) (L : ℕ) (bound : ∀ i, 0 ≤ x i ∧ x i < 2^L)
    (k : Fin (2*n)) (hk : k.val+1 < 2*n) :
    Minimum (score x k) (stage x L L (target k)) := by
  have eq : topBits x L L = x := by funext z; simp [topBits]
  have proof := stage_correct x L bound k hk L le_rfl
  rw [eq] at proof
  exact proof

end MinPlusScaling
#print axioms MinPlusScaling.ask_iff
#print axioms MinPlusScaling.step_stage
#print axioms MinPlusScaling.stage_limit
#print axioms MinPlusScaling.minimum
