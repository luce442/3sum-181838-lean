/-
  Ordinary array statement, with no diagonal subtypes in the specification.
  The padded input uses four slots for each pair of input values.
  Only the logical 2*n-1 output positions are specified.
-/
import Submission.MinPlusLocal.MinConv
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
open Boost Finset MinPlusLayout MinPlusScaling MinPlusAccess MinPlusTime MinPlusResult
namespace MinPlusArrays

structure InputArrays (κ : ℕ) where
  n : ℕ
  A : ℕ → ℤ
  B : ℕ → ℤ
  ma : ∀ i < n, (A i).natAbs ≤ (4*n+2)^κ
  mb : ∀ i < n, (B i).natAbs ≤ (4*n+2)^κ

variable {κ : ℕ}

def packed (u : InputArrays κ) : Values u.n := raw u.n u.A u.B (fun _ => 0)

theorem magnitude (u : InputArrays κ) (z : Slot u.n) :
    (packed u z).natAbs ≤ (4*u.n+2)^κ := by
  unfold packed raw
  split
  · apply u.ma
    unfold index
    split <;> omega
  · split
    · apply u.mb
      unfold index
      split <;> omega
    · simp

def asProblem (u : InputArrays κ) : Problem κ := ⟨u.n,packed u,magnitude u⟩

def Spec (u : InputArrays κ) (y : Result u.n) : Prop :=
  ∀ k : Fin (2*u.n), k.val+1 < 2*u.n →
    let v := y.value (target k)
    let l := y.first (target k)
    let c := y.ways (target k)
    (∀ i j : ℕ, i < u.n → j < u.n → i+j=k.val → v ≤ u.A i+u.B j) ∧
    (∃ i j : ℕ, i < u.n ∧ j < u.n ∧ i+j=k.val ∧ u.A i+u.B j = v ∧ l=i) ∧
    (∀ i j : ℕ, i < u.n → j < u.n → i+j=k.val → u.A i+u.B j = v → l ≤ (i : ℤ)) ∧
    c = (((univ : Finset (Fin u.n × Fin u.n)).filter
      (fun p => p.1.val+p.2.val = k.val ∧ u.A p.1.val+u.B p.2.val=v)).card : ℤ)

theorem spec_of_correct (u : InputArrays κ) (y : Result u.n) (h : Correct (packed u) y) :
    Spec u y := by
  intro k hk
  obtain ⟨low,⟨r,he,hl⟩,least,ways⟩ := h k hk
  have scores (s : Diag k) :
      score (packed u) k s = u.A s.val.1.val + u.B s.val.2.val := by
    simp only [score,packed,raw_left,raw_right]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hi hj eq
    let s : Diag k := ⟨(⟨i,hi⟩,⟨j,hj⟩),eq⟩
    exact (low.1 s).trans_eq (scores s)
  · exact ⟨_,_,r.val.1.isLt,r.val.2.isLt,r.property,(scores r).symm.trans he,hl⟩
  · intro i j hi hj eq hit
    let s : Diag k := ⟨(⟨i,hi⟩,⟨j,hj⟩),eq⟩
    exact least s ((scores s).trans hit)
  · refine ways.trans ?_
    apply congrArg Int.ofNat
    apply congrArg Finset.card
    apply Finset.ext
    rintro ⟨i,j⟩
    simp [matching,aAt,bAt,packed,raw_left,raw_right]

/-- Can is measured with parameter 4*n. The input already has zeros in
    the 2*n spare slots and the three output vectors use the target slots.
    Both changes of representation take linear time. -/
def SolvesArrays (r : ℚ) : Prop :=
  ∀ κ : ℕ, ∃ y : ∀ u : InputArrays κ, Result u.n,
    (∀ u, Spec u (y u)) ∧
    Runs r (fun u : InputArrays κ => 4*u.n) (fun u => array (packed u)) (fun u => (y u).table)

theorem ordinary {r : ℚ} (h : Solved r) : SolvesArrays r := by
  intro κ
  obtain ⟨answer,ok,t,pos,bound,program⟩ := h κ
  refine ⟨fun u => answer (asProblem u),?_,t,pos,bound,?_⟩
  · exact fun u => spec_of_correct u _ (ok (asProblem u))
  · exact program.weaken (asProblem (κ := κ))

theorem reduction {r : ℚ} (hr : 1 < r) (q : MinPlusLoop.BatchQueries r) : SolvesArrays r :=
  ordinary (MinPlusResult.solve r hr q)

end MinPlusArrays

#print axioms MinPlusArrays.spec_of_correct
#print axioms MinPlusArrays.reduction
