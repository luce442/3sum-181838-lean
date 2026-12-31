/-
  Exact multiplicities via an integer determinant quotient.
  SPDX-License-Identifier: Apache-2.0

  Uses the detector of Max Petersen and the Fast/Value interface of Tao He,
  both from the fixed 3SUM source tree. The perturbation and exact division
  recover a mass instead of just testing membership.
-/
import Submission.Boost.DetectMeasure
import Submission.Boost.Digits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
open Finset ThreeSum.FiniteMomentZeroDetector
namespace Boost.Detect.Count

variable {t : ℕ} (v w : Fin t → ℤ)

/-- Add one atom at the requested value before evaluating a determinant. -/
def amended (a : ℤ) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => moment v w (i.val+j.val) + a^(i.val+j.val)

theorem amended_at (j : Fin t) :
    amended v w (v j) t = hankel v (fun i => w i + if i = j then 1 else 0) t := by
  ext r s
  simp [amended, hankel, moment, add_mul, sum_add_distrib, ite_mul]

/-- Only the factor at the chosen mode changes in the Vandermonde formula. -/
theorem determinant_ratio (hv : Function.Injective v) (hw : ∀ j, w j ≠ 0)
    (j : Fin t) :
    (hankel v w t).det / ((amended v w (v j) t).det - (hankel v w t).det) = w j := by
  let w' : Fin t → ℤ := fun i => w i + if i = j then 1 else 0
  have prod : ∏ i, w' i = (∏ i ∈ univ.erase j, w i) * (w j + 1) := by
    rw [← prod_erase_mul _ w' (mem_univ j)]
    apply congrArg₂ (· * ·)
    · apply prod_congr rfl
      intro i hi
      simp [w', (mem_erase.mp hi).1]
    · simp [w']
  have old : ∏ i, w i = (∏ i ∈ univ.erase j, w i) * w j :=
    (prod_erase_mul _ _ (mem_univ j)).symm
  let a := (hankel v w t).det
  let b := (amended v w (v j) t).det - a
  have eq : a = w j * b := by
    dsimp only [a,b]
    rw [amended_at, det_hankel_formula, det_hankel_formula]
    change _ = w j * ((Matrix.vandermonde v).det ^ 2 * (∏ i, w' i) - _)
    rw [prod,old]
    ring
  have nz : b ≠ 0 := by
    intro hn
    exact det_hankel_support_ne_zero v w hv hw (eq.trans (by rw [hn,mul_zero]))
  change a / b = w j
  rw [eq, Int.mul_ediv_cancel _ nz]

/-- This helper is invoked only for a mode known to occur. A singular top
    determinant causes a recursive trial with the next smaller order. -/
def estimate (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 =>
      let h := (hankel v w (k+1)).det
      if h = 0 then estimate a k else h / ((amended v w a (k+1)).det - h)

theorem estimate_at (hv : Function.Injective v) (hw : ∀ j, w j ≠ 0)
    (j : Fin t) (K : ℕ) (ht : t ≤ K) : estimate v w (v j) K = w j := by
  induction K with
  | zero =>
    have impossible := j.isLt
    omega
  | succ k ih =>
    rcases ht.eq_or_lt with he|hl
    · subst t
      simp only [estimate, if_neg (det_hankel_support_ne_zero v w hv hw)]
      exact determinant_ratio v w hv hw j
    · simp only [estimate, if_pos (det_hankel_eq_zero_of_support_lt v w hl)]
      exact ih (by omega)

variable {I : Type} {n : I → ℕ} {e : I → Val}

theorem estimate_fast {l : I → ℕ} (x y : ∀ i, Fin (l i) → ℤ) (a : I → ℤ) (K : ℕ)
    (ha : Value n e a) (hm : ∀ k ≤ 2*K, Value n e (fun i => moment (x i) (y i) k)) :
    FastZ n e (fun i => estimate (x i) (y i) (a i) K) := by
  induction K with
  | zero => exact FastZ.const 0
  | succ k ih =>
    have base : Value n e (fun i => (hankel (x i) (y i) (k+1)).det) := by
      apply Value.det
      intro u r
      exact hm (u.val+r.val) (by omega)
    have extra : Value n e (fun i => (amended (x i) (y i) (a i) (k+1)).det) := by
      apply Value.det
      intro u r
      exact (hm (u.val+r.val) (by omega)).add (ha.pow _)
    have diff := extra.sub base
    exact base.zero.iteZ (ih fun r hr => hm r (by omega))
      (base.fast.div diff.fast base.poly diff.poly)

/-- Full bounded-support query interface. This also handles empty records,
    zero keys, repeated keys and a target outside the support. -/
theorem frequency_fast {A : I → Type}
    (s : ∀ i, Finset (A i)) (f : ∀ i, A i → ℤ) (a : I → ℤ) (K : ℕ)
    (ha : Value n e a) (hs : ∀ i, ((s i).image (f i)).card ≤ K)
    (hm : ∀ k ≤ 2*K, Value n e (fun i => ∑ z ∈ s i, f i z ^ k)) :
    FastZ n e (fun i => ((s i).filter fun z => f i z = a i).card) := by
  have membership := membership_fast s f a K ha hs hm
  have accessible := estimate_fast (fun i => modes (s i) (f i))
    (fun i => masses (s i) (f i)) a K ha (by
      intro k hk
      simp_rw [moment_eq]
      exact hm k hk)
  apply (membership.iteZ accessible (FastZ.const 0)).congr
  intro i
  by_cases hit : a i ∈ (s i).image (f i)
  · simp only [if_pos hit]
    obtain ⟨j,hj⟩ := (modes_mem _ _ _).mpr hit
    rw [← hj, estimate_at _ _ (modes_inj _ _) (masses_ne _ _) j K (hs i)]
    rfl
  · have hempty : (s i).filter (fun z => f i z = a i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨inside,eq⟩ := mem_filter.mp hz
      exact hit (mem_image.mpr ⟨z,inside,eq⟩)
    simp [hit,hempty]

end Boost.Detect.Count

#print axioms Boost.Detect.Count.determinant_ratio
#print axioms Boost.Detect.Count.frequency_fast
