/-
  Signed values, the least minimizing left index, and the multiplicity of
  the minimum. The extra equality query uses the original, unperturbed data.
-/
import Submission.MinPlusLocal.Scaling
import Submission.MinPlusLocal.Access
import Submission.MinPlusLocal.Budget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
open Boost MinPlusCore MinPlusLayout MinPlusScaling MinPlusAccess MinPlusTime
namespace MinPlusResult

variable {n : ℕ}

/-- A convenient fixed width encoding, with a nonnegative offset M. -/
def radix (n : ℕ) : ℤ := ((n+1 : ℕ) : ℤ)

def encode (x : Values n) (M : ℕ) : Values n := fun i =>
  radix n * (x i+M) + if i.val%4 = 0 then (index i.val : ℤ) else 0

theorem nonneg (x : Values n) (M : ℕ) (hx : ∀ i, (x i).natAbs ≤ M) :
    ∀ i, 0 ≤ encode x M i := by
  intro i
  have h : 0 ≤ x i+(M : ℤ) := by have := hx i; omega
  have r : 0 ≤ radix n := Int.natCast_nonneg _
  exact add_nonneg (mul_nonneg r h) (by split <;> omega)

theorem score_encode (x : Values n) (M : ℕ) (k : Fin (2*n)) (r : Diag k) :
    score (encode x M) k r = radix n * (score x k r + 2*M) + r.val.1.val := by
  have hl : (left r.val.1).val%4 = 0 := by change (4*r.val.1.val)%4 = 0; omega
  have hr : (right r.val.2).val%4 = 1 := by change (4*r.val.2.val+1)%4 = 1; omega
  simp only [score,encode,hl,hr,index_left,if_true,one_ne_zero,if_false]
  ring

structure Result (n : ℕ) where
  value : Values n
  first : Values n
  ways : Values n

def Result.table (y : Result n) : Val :=
  .pair (array y.value) (.pair (array y.first) (array y.ways))

def values (d : Values n) (M : ℕ) : Values n := fun z => d z / radix n - 2*M
def witness (d : Values n) : Values n := fun z => d z - radix n * (d z / radix n)

def decode (x : Values n) (M : ℕ) (d : Values n) : Result n :=
  ⟨values d M, witness d, MinPlusLayout.count (gate x (values d M))⟩

def Correct (x : Values n) (y : Result n) : Prop :=
  ∀ k : Fin (2*n), k.val+1 < 2*n →
    let z := target k
    Minimum (score x k) (y.value z) ∧
    (∃ r : Diag k, score x k r = y.value z ∧ y.first z = r.val.1.val) ∧
    (∀ r : Diag k, score x k r = y.value z → y.first z ≤ (r.val.1.val : ℤ)) ∧
    y.ways z = ((matching n (aAt x) (bAt x) (fun _ => y.value z) k.val).card : ℤ)

theorem decode_ok (x : Values n) (M : ℕ) (d : Values n)
    (optimal : ∀ k : Fin (2*n), k.val+1 < 2*n →
      Minimum (score (encode x M) k) (d (target k))) :
    Correct x (decode x M d) := by
  intro k hk
  let z := target k
  obtain ⟨low,r,hit⟩ := optimal k hk
  have bounds (s : Diag k) : 0 ≤ (s.val.1.val : ℤ) ∧ (s.val.1.val : ℤ) < radix n := by
    unfold radix
    have := s.val.1.isLt
    omega
  have pos : 0 < radix n := by unfold radix; omega
  have encoded : d z = radix n * (score x k r + 2*M) + r.val.1.val :=
    hit.symm.trans (score_encode x M k r)
  have div : d z / radix n = score x k r + 2*M := by
    rw [encoded, Int.mul_add_ediv_left _ _ pos.ne',
      Int.ediv_eq_zero_of_lt (bounds r).1 (bounds r).2,add_zero]
  have val : values d M z = score x k r := by
    unfold values
    rw [div]
    omega
  have first : witness d z = r.val.1.val := by
    unfold witness
    rw [div,encoded]
    ring
  have order (s : Diag k) :
      score x k r < score x k s ∨
      (score x k r = score x k s ∧ (r.val.1.val : ℤ) ≤ (s.val.1.val : ℤ)) := by
    have h := low s
    rw [show d (target k) = _ from encoded,score_encode] at h
    have hh := (tie_order _ _ _ _ _ pos (bounds r).1 (bounds r).2 (bounds s).1 (bounds s).2).mp h
    omega
  change Minimum _ (values d M z) ∧
    (∃ s : Diag k, score x k s = values d M z ∧ witness d z = s.val.1.val) ∧
    (∀ s : Diag k, score x k s = values d M z → witness d z ≤ (s.val.1.val : ℤ)) ∧
    MinPlusLayout.count (gate x (values d M)) z = _
  refine ⟨⟨?_,r,val.symm⟩,⟨r,val.symm,first⟩,?_,?_⟩
  · intro s
    have := order s
    omega
  · intro s hs
    have := order s
    omega
  · rw [gate_local,gate_raw]
    exact transfer (aAt x) (bAt x) (fun _ => values d M z) k

theorem from_loop (x : Values n) (M L : ℕ)
    (hx : ∀ i, (x i).natAbs ≤ M) (upper : ∀ i, encode x M i < 2^L) :
    Correct x (decode x M (stage (encode x M) L L)) := by
  apply decode_ok
  exact fun k hk => MinPlusScaling.minimum _ _ (fun i => ⟨nonneg x M hx i, upper i⟩) k hk

/-- All arrays of a fixed polynomial magnitude are represented. The two
    non-source cells per block may have arbitrary bounded values. -/
structure Problem (κ : ℕ) where
  n : ℕ
  data : Values n
  mag : ∀ i, (data i).natAbs ≤ (4*n+2)^κ

def Solved (r : ℚ) : Prop :=
  ∀ κ : ℕ, ∃ y : ∀ u : Problem κ, Result u.n,
    (∀ u, Correct u.data (y u)) ∧
    Runs r (fun u : Problem κ => 4*u.n) (fun u => array u.data) (fun u => (y u).table)

end MinPlusResult

#print axioms MinPlusResult.decode_ok
#print axioms MinPlusResult.from_loop
