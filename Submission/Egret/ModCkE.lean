/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModCkE of the Egret APSP proof (verifier PR #444). -/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option maxHeartbeats 1800000

/-!
# ModCk: certificate layer for the barycenter price tests -- expressions and their majorants

`E` is a tiny expression syntax. The forms of `verify.py` (`dense`, `J`, mass forms) are written once as `E`
trees over integer constants. The kernel evaluates them at integers (`evalZ`); the proofs interpret the same
tree in `MvPolynomial (Fin 3) ℤ` (and in `ℝ`).  `bnd` is a submultiplicative bound for the `ℓ¹` norm of the
coefficients (sum of absolute values), used to certify that no digit of a Kronecker evaluation overflows.
-/

namespace APSPResearch
namespace Modular
namespace Ck

inductive E : Type
  | var (i : ℕ)
  | const (c : ℤ)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)

namespace E

def eval {R : Type*} [CommRing R] (σ : ℕ → R) : E → R
  | var i => σ i
  | const c => (c : R)
  | add a b => a.eval σ + b.eval σ
  | sub a b => a.eval σ - b.eval σ
  | mul a b => a.eval σ * b.eval σ

/-- Kernel-friendly integer evaluation. -/
def evalZ (σ : ℕ → ℤ) : E → ℤ
  | var i => σ i
  | const c => c
  | add a b => a.evalZ σ + b.evalZ σ
  | sub a b => a.evalZ σ - b.evalZ σ
  | mul a b => a.evalZ σ * b.evalZ σ

theorem eval_int (σ : ℕ → ℤ) (e : E) : e.eval σ = e.evalZ σ := by
  induction e <;> simp_all [eval, evalZ]

/-- Bound on the `ℓ¹` norm of the coefficients, given bounds `v i` on the variables. -/
def bnd (v : ℕ → ℕ) : E → ℕ
  | var i => v i
  | const c => c.natAbs
  | add a b => a.bnd v + b.bnd v
  | sub a b => a.bnd v + b.bnd v
  | mul a b => a.bnd v * b.bnd v

/-- Homogeneity degree (checked by computation). -/
def hdeg : E → Option ℕ
  | var _ => some 1
  | const _ => some 0
  | add a b => match a.hdeg, b.hdeg with
      | some x, some y => if x = y then some x else none
      | _, _ => none
  | sub a b => match a.hdeg, b.hdeg with
      | some x, some y => if x = y then some x else none
      | _, _ => none
  | mul a b => match a.hdeg, b.hdeg with
      | some x, some y => some (x + y)
      | _, _ => none

end E

section Poly
open MvPolynomial

abbrev P3 := MvPolynomial (Fin 3) ℤ

/-- `ℓ¹` norm of the coefficients. -/
noncomputable def l1 (p : P3) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem l1_monomial_le (m : Fin 3 →₀ ℕ) (c : ℤ) : l1 (monomial m c) ≤ c.natAbs := by
  classical
  unfold l1
  by_cases hc : c = 0
  · simp [hc]
  · rw [support_monomial, ite_eq_right_iff.mpr (fun h => absurd h hc)]; simp

theorem l1_add_le (p q : P3) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  unfold l1
  calc ∑ m ∈ (p + q).support, ((p + q).coeff m).natAbs
      ≤ ∑ m ∈ p.support ∪ q.support, ((p + q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (support_add)
    _ ≤ ∑ m ∈ p.support ∪ q.support, ((p.coeff m).natAbs + (q.coeff m).natAbs) := by
        apply Finset.sum_le_sum; intro m _
        rw [coeff_add]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs +
          ∑ m ∈ p.support ∪ q.support, (q.coeff m).natAbs := Finset.sum_add_distrib
    _ = l1 p + l1 q := by
        congr 1
        · symm; apply Finset.sum_subset Finset.subset_union_left
          intro m _ hm; simp [mem_support_iff] at hm; simp [hm]
        · symm; apply Finset.sum_subset Finset.subset_union_right
          intro m _ hm; simp [mem_support_iff] at hm; simp [hm]

theorem l1_neg (p : P3) : l1 (-p) = l1 p := by
  unfold l1; simp [support_neg, coeff_neg]

theorem l1_sub_le (p q : P3) : l1 (p - q) ≤ l1 p + l1 q := by
  rw [sub_eq_add_neg]; simpa [l1_neg] using l1_add_le p (-q)

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → P3) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem l1_mul_le (p q : P3) : l1 (p * q) ≤ l1 p * l1 q := by
  classical
  rw [mul_def]
  unfold Finsupp.sum
  refine (l1_sum_le _ _).trans ?_
  unfold l1
  rw [Finset.sum_mul_sum]
  apply Finset.sum_le_sum; intro a _
  refine (l1_sum_le _ _).trans ?_
  apply Finset.sum_le_sum; intro b _
  refine (l1_monomial_le _ _).trans ?_
  rw [Int.natAbs_mul]; exact le_rfl

theorem l1_intCast_le (c : ℤ) : l1 (c : P3) ≤ c.natAbs := by
  have : (c : P3) = monomial 0 c := by rw [← C_apply]; exact (map_intCast (C : ℤ →+* P3) c).symm
  rw [this]; exact l1_monomial_le _ _

theorem l1_X_le (i : Fin 3) : l1 (X i : P3) ≤ 1 := by
  have : (X i : P3) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this]; simpa using l1_monomial_le (Finsupp.single i 1) 1

theorem eval_l1_le (σ : ℕ → P3) (v : ℕ → ℕ) (hσ : ∀ i, l1 (σ i) ≤ v i) (e : E) :
    l1 (e.eval σ) ≤ e.bnd v := by
  induction e with
  | var i => exact hσ i
  | const c => exact l1_intCast_le c
  | add a b iha ihb => exact (l1_add_le _ _).trans (Nat.add_le_add iha ihb)
  | sub a b iha ihb => exact (l1_sub_le _ _).trans (Nat.add_le_add iha ihb)
  | mul a b iha ihb => exact (l1_mul_le _ _).trans (Nat.mul_le_mul iha ihb)

theorem eval_homog (σ : ℕ → P3) (hσ : ∀ i, (σ i).IsHomogeneous 1) (e : E) (d : ℕ)
    (h : e.hdeg = some d) : (e.eval σ).IsHomogeneous d := by
  induction e generalizing d with
  | var i => simp [E.hdeg] at h; subst h; exact hσ i
  | const c =>
    simp [E.hdeg] at h; subst h
    have : (c : P3) = C c := (map_intCast (C : ℤ →+* P3) c).symm
    simp only [E.eval]; rw [this]; exact isHomogeneous_C _ _
  | add a b iha ihb =>
    simp only [E.hdeg] at h
    rcases ha : a.hdeg with _ | x <;> rcases hb : b.hdeg with _ | y <;> simp [ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (iha _ ha).add (ihb _ hb)
  | sub a b iha ihb =>
    simp only [E.hdeg] at h
    rcases ha : a.hdeg with _ | x <;> rcases hb : b.hdeg with _ | y <;> simp [ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (iha _ ha).sub (ihb _ hb)
  | mul a b iha ihb =>
    simp only [E.hdeg] at h
    rcases ha : a.hdeg with _ | x <;> rcases hb : b.hdeg with _ | y <;> simp [ha, hb] at h
    subst h
    exact (iha _ ha).mul (ihb _ hb)

end Poly

end Ck
end Modular
end APSPResearch
