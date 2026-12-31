/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactGeom2 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactCorner

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — Angular Relaxation, Integral Identity, & Assembly (ModSrContactGeom2)

Formalization of `contacts.md` §3 and assembly with §1, §2, §4:

* **§3a (Half-angle identity):**
  - `srAngle A B J`: angle opposite `A` in a triangle with sides `A, B, J`.
  - `sr_angle_sign`: `A ≤ B ↔ srAngle A B J ≤ srAngle B A J`.
  - `sr_half_angle_sin`:
    `sin (|θ₀ - θ₂| / 2) = (|A - B| / J) * √(1 - (J² - (A - B)²) / (4 A B))`.

* **§3b (Exact `arcsin` integral identity):**
  - `sr_arcsin_integral`: for every `c ≥ 0`,
    `∫ t in (0 : ℝ)..1, Real.arcsin (min 1 (c / √(1 - t²))) = (π / 2) * min c 1`.

* **§3c (Angular relaxation (3) and two linear inequalities (4)):**
  - `srPhi`: `φ = (z / π) ∫₀¹ (θ₀(t) - θ₂(t)) dt`.
  - `sr_angular_relaxation`: `sign(φ) = sign(y)` and `a₀ |y| ≤ q |φ| ≤ U_* a₀ |y|`.
  - `sr_two_linear_ineq`: from `Y ≥ |φ - ζ|` and (3), derive the two linear inequalities (4)
    in both cases `ζ ≥ -a₀ d_*` (`σ = +1`) and `ζ < -a₀ d_*` (`σ = -1`).

* **§3d (Joint hemisphere comparison → `ζ`, and contact-geometry cell contradiction):**
  - `sr_zeta_of_hemisphere_pair`: from `w₊(c₁) + w₋(c₂) ≤ 1` for all pairs of contacts,
    there exists a single `ζ` with `|φ(c) - ζ| ≤ 2 - (l₀(c) + l₁(c) + l₂(c))` for all `c`.
  - `sr_contact_cell_contradiction`: combines §2 (IVT zero), §3 (angular relaxation + (4)),
    and §4 (5-vertex corner test + retained-side inequality (6) + Farkas contradiction) to
    rule out a putative price violation on a contact cell.
-/

namespace APSPResearch
namespace Modular

open Classical MeasureTheory Set Filter Topology

/-! ## §3a. Half-angle identity -/

section HalfAngle

/-- Angle opposite side `A` in a triangle with sides `A, B, J`. -/
noncomputable def srAngle (A B J : ℝ) : ℝ :=
  Real.arccos ((B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J))

theorem srAngle_mem_Icc (A B J : ℝ) : srAngle A B J ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem srAngle_cos_mem (A B J : ℝ) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (htri1 : |A - B| ≤ J) (htri2 : J ≤ A + B) :
    (B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hAB := abs_le.mp htri1
  have hden : 0 < 2 * B * J := by positivity
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

theorem sr_angle_sign (A B J : ℝ) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (_htri1 : |A - B| ≤ J) (htri2 : J ≤ A + B) :
    (A ≤ B → srAngle A B J ≤ srAngle B A J) ∧
    (B ≤ A → srAngle B A J ≤ srAngle A B J) := by
  have hcos_diff :
      (B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J) - (A ^ 2 + J ^ 2 - B ^ 2) / (2 * A * J) =
        (B - A) * ((A + B) ^ 2 - J ^ 2) / (2 * A * B * J) := by
    field_simp; ring
  have hsq : 0 ≤ (A + B) ^ 2 - J ^ 2 := by nlinarith
  have hden : 0 < 2 * A * B * J := by positivity
  constructor
  · intro hAB
    apply Real.arccos_le_arccos
    have : 0 ≤ (B - A) * ((A + B) ^ 2 - J ^ 2) / (2 * A * B * J) :=
      div_nonneg (mul_nonneg (by linarith) hsq) hden.le
    linarith
  · intro hBA
    apply Real.arccos_le_arccos
    have : (B - A) * ((A + B) ^ 2 - J ^ 2) / (2 * A * B * J) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq) hden.le
    linarith

/-- **Half-angle identity** (`contacts.md` §3 line 164):
`sin (|θ₀ - θ₂| / 2) = (|A - B| / J) * √(1 - (J² - (A - B)²) / (4 A B))`. -/
theorem sr_half_angle_sin (A B J : ℝ) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (htri1 : |A - B| ≤ J) (htri2 : J ≤ A + B) :
    Real.sin (|srAngle A B J - srAngle B A J| / 2) =
      (|A - B| / J) * Real.sqrt (1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B)) := by
  set θ0 := srAngle A B J
  set θ2 := srAngle B A J
  have hc0 : Real.cos θ0 = (B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J) :=
    Real.cos_arccos (srAngle_cos_mem A B J hA hB hJ htri1 htri2).1
      (srAngle_cos_mem A B J hA hB hJ htri1 htri2).2
  have htri1' : |B - A| ≤ J := by rwa [abs_sub_comm]
  have htri2' : J ≤ B + A := by linarith
  have hc2 : Real.cos θ2 = (A ^ 2 + J ^ 2 - B ^ 2) / (2 * A * J) :=
    Real.cos_arccos (srAngle_cos_mem B A J hB hA hJ htri1' htri2').1
      (srAngle_cos_mem B A J hB hA hJ htri1' htri2').2
  -- Heron discriminant `Δ = ((A + B)² - J²)(J² - (A - B)²) ≥ 0`
  set Δ := ((A + B) ^ 2 - J ^ 2) * (J ^ 2 - (A - B) ^ 2)
  have hAB := abs_le.mp htri1
  have hΔ : 0 ≤ Δ := mul_nonneg (by nlinarith) (by nlinarith)
  have hs0 : Real.sin θ0 = Real.sqrt Δ / (2 * B * J) := by
    have hnn : 0 ≤ Real.sin θ0 := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsq : Real.sin θ0 ^ 2 = (Real.sqrt Δ / (2 * B * J)) ^ 2 := by
      rw [Real.sin_sq, hc0, div_pow, div_pow, Real.sq_sqrt hΔ]
      simp only [Δ]; field_simp; ring
    exact (pow_left_inj₀ hnn (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  have hs2 : Real.sin θ2 = Real.sqrt Δ / (2 * A * J) := by
    have hnn : 0 ≤ Real.sin θ2 := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsq : Real.sin θ2 ^ 2 = (Real.sqrt Δ / (2 * A * J)) ^ 2 := by
      rw [Real.sin_sq, hc2, div_pow, div_pow, Real.sq_sqrt hΔ]
      simp only [Δ]; field_simp; ring
    exact (pow_left_inj₀ hnn (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  -- Both sides of the target are nonnegative, so compare their squares.
  have hdiff_le : |θ0 - θ2| ≤ Real.pi := by
    have h0 := srAngle_mem_Icc A B J
    have h2 := srAngle_mem_Icc B A J
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]
  have hLHS_nn : 0 ≤ Real.sin (|θ0 - θ2| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hdiff_le, Real.pi_pos])
  have hRHS_nn : 0 ≤ (|A - B| / J) * Real.sqrt (1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B)) := by
    positivity
  apply (pow_left_inj₀ hLHS_nn hRHS_nn (by norm_num : 2 ≠ 0)).mp
  have hsin_half : Real.sin (|θ0 - θ2| / 2) ^ 2 = (1 - Real.cos (θ0 - θ2)) / 2 := by
    have h1 := Real.cos_two_mul (|θ0 - θ2| / 2)
    have h2 : 2 * (|θ0 - θ2| / 2) = |θ0 - θ2| := by ring
    rw [h2, Real.cos_abs] at h1
    have h3 := Real.sin_sq_add_cos_sq (|θ0 - θ2| / 2)
    linarith
  have hrad : 0 ≤ 1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B) := by
    have : 1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B) = ((A + B) ^ 2 - J ^ 2) / (4 * A * B) := by
      field_simp; ring
    rw [this]; exact div_nonneg (by nlinarith) (by positivity)
  rw [hsin_half, Real.cos_sub, hc0, hc2, hs0, hs2, mul_pow, div_pow, sq_abs, Real.sq_sqrt hrad]
  have hss : Real.sqrt Δ / (2 * B * J) * (Real.sqrt Δ / (2 * A * J)) = Δ / (4 * A * B * J ^ 2) := by
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hΔ]; ring
  rw [hss]
  simp only [Δ]
  field_simp
  ring

end HalfAngle

/-! ## §3b. Exact `arcsin` integral identity -/

section ArcsinIntegral

/-- Antiderivative of `t ↦ arcsin (c / √(1 - t²))` on `[0, √(1 - c²)]` for `0 < c < 1`. -/
private noncomputable def srArcsinAntideriv (c t : ℝ) : ℝ :=
  t * Real.arcsin (c / Real.sqrt (1 - t ^ 2)) +
    c * Real.arcsin (t / Real.sqrt (1 - c ^ 2)) -
    Real.arcsin (c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)))

private theorem srArcsinAntideriv_hasDerivAt {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht0 : 0 < t) (ht1 : t < Real.sqrt (1 - c ^ 2)) :
    HasDerivAt (srArcsinAntideriv c) (Real.arcsin (c / Real.sqrt (1 - t ^ 2))) t := by
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hsc : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1c2
  have hct : t ^ 2 < 1 - c ^ 2 := by
    have := sq_lt_sq' (by linarith) ht1
    rwa [Real.sq_sqrt h1c2.le] at this
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1ct : 0 < 1 - c ^ 2 - t ^ 2 := by linarith
  have hst : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t2
  have hsct : 0 < Real.sqrt (1 - c ^ 2 - t ^ 2) := Real.sqrt_pos.mpr h1ct
  -- Derivative of `u(t) = √(1 - t²)` is `-t / √(1 - t²)`.
  have hdu : HasDerivAt (fun x => Real.sqrt (1 - x ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    have hsqrt := hinner.sqrt h1t2.ne'
    convert hsqrt using 1; ring
  -- Term 1: `t * arcsin (c / √(1 - t²))`
  have hd_q1 : HasDerivAt (fun x => c / Real.sqrt (1 - x ^ 2))
      (c * t / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
    have hq := (hasDerivAt_const t c).div hdu hst.ne'
    refine hq.congr_deriv ?_
    rw [Real.sq_sqrt h1t2.le]; field_simp; ring
  have hq1_lt : c / Real.sqrt (1 - t ^ 2) < 1 := by
    rw [div_lt_one hst]
    have : c ^ 2 < 1 - t ^ 2 := by linarith
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
      _ < Real.sqrt (1 - t ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) this
  have hq1_gt : -1 < c / Real.sqrt (1 - t ^ 2) := by
    have : 0 < c / Real.sqrt (1 - t ^ 2) := div_pos hc0 hst
    linarith
  have hd_a1 : HasDerivAt (fun x => Real.arcsin (c / Real.sqrt (1 - x ^ 2)))
      ((Real.sqrt (1 - (c / Real.sqrt (1 - t ^ 2)) ^ 2))⁻¹ *
        (c * t / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))) t := by
    have h := (Real.hasDerivAt_arcsin hq1_gt.ne' hq1_lt.ne).comp t hd_q1
    simpa only [Function.comp_def, one_div] using h
  have hd_t1 : HasDerivAt (fun x => x * Real.arcsin (c / Real.sqrt (1 - x ^ 2)))
      (1 * Real.arcsin (c / Real.sqrt (1 - t ^ 2)) +
        t * ((Real.sqrt (1 - (c / Real.sqrt (1 - t ^ 2)) ^ 2))⁻¹ *
          (c * t / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))))) t :=
    (hasDerivAt_id t).mul hd_a1
  -- Term 2: `c * arcsin (t / √(1 - c²))`
  have hd_q2 : HasDerivAt (fun x => x / Real.sqrt (1 - c ^ 2)) (1 / Real.sqrt (1 - c ^ 2)) t :=
    (hasDerivAt_id t).div_const _
  have hq2_lt : t / Real.sqrt (1 - c ^ 2) < 1 := (div_lt_one hsc).mpr ht1
  have hq2_gt : -1 < t / Real.sqrt (1 - c ^ 2) := by
    have : 0 < t / Real.sqrt (1 - c ^ 2) := div_pos ht0 hsc
    linarith
  have hd_t2 : HasDerivAt (fun x => c * Real.arcsin (x / Real.sqrt (1 - c ^ 2)))
      (c * ((Real.sqrt (1 - (t / Real.sqrt (1 - c ^ 2)) ^ 2))⁻¹ *
        (1 / Real.sqrt (1 - c ^ 2)))) t := by
    simpa [Function.comp] using ((Real.hasDerivAt_arcsin hq2_gt.ne' hq2_lt.ne).comp t hd_q2).const_mul c
  -- Term 3: `arcsin (c * t / (√(1 - c²) * √(1 - t²)))`
  have hd_q3 : HasDerivAt (fun x => c * x / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - x ^ 2)))
      (c / (Real.sqrt (1 - c ^ 2) * (1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
    have hnum : HasDerivAt (fun x => c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hden : HasDerivAt (fun x => Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - x ^ 2))
        (Real.sqrt (1 - c ^ 2) * (-t / Real.sqrt (1 - t ^ 2))) t := hdu.const_mul _
    have hq := hnum.div hden (mul_pos hsc hst).ne'
    refine hq.congr_deriv ?_
    rw [mul_pow, Real.sq_sqrt h1c2.le, Real.sq_sqrt h1t2.le]
    field_simp
    rw [Real.sq_sqrt h1c2.le, Real.sq_sqrt h1t2.le]; ring
  have hq3_lt : c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) < 1 := by
    rw [div_lt_one (mul_pos hsc hst)]
    have hsq : (c * t) ^ 2 < (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1c2.le, Real.sq_sqrt h1t2.le]; nlinarith
    nlinarith [mul_pos hc0 ht0, mul_pos hsc hst]
  have hq3_gt : -1 < c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) := by
    have : 0 < c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) :=
      div_pos (mul_pos hc0 ht0) (mul_pos hsc hst)
    linarith
  have hd_t3 : HasDerivAt (fun x => Real.arcsin (c * x / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - x ^ 2))))
      ((Real.sqrt (1 - (c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2))) ^ 2))⁻¹ *
        (c / (Real.sqrt (1 - c ^ 2) * (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))) t := by
    have h := (Real.hasDerivAt_arcsin hq3_gt.ne' hq3_lt.ne).comp t hd_q3
    simpa only [Function.comp_def, one_div] using h
  -- Simplify the three square roots in the denominators.
  have hs1 : Real.sqrt (1 - (c / Real.sqrt (1 - t ^ 2)) ^ 2) =
      Real.sqrt (1 - c ^ 2 - t ^ 2) / Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_div h1ct.le, div_pow, Real.sq_sqrt h1t2.le]; congr 1; field_simp; ring
  have hs2 : Real.sqrt (1 - (t / Real.sqrt (1 - c ^ 2)) ^ 2) =
      Real.sqrt (1 - c ^ 2 - t ^ 2) / Real.sqrt (1 - c ^ 2) := by
    rw [← Real.sqrt_div h1ct.le, div_pow, Real.sq_sqrt h1c2.le]; congr 1; field_simp
  have hs3 : Real.sqrt (1 - (c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2))) ^ 2) =
      Real.sqrt (1 - c ^ 2 - t ^ 2) / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) := by
    rw [← Real.sqrt_mul h1c2.le, ← Real.sqrt_div h1ct.le, div_pow, mul_pow,
      Real.sq_sqrt (mul_pos h1c2 h1t2).le]
    congr 1; field_simp; ring
  refine ((hd_t1.add hd_t2).sub hd_t3).congr_deriv ?_
  rw [hs1, hs2, hs3]
  field_simp
  ring

/-- **Exact `arcsin` integral identity** (`contacts.md` §3 line 173):
`∫ t in (0 : ℝ)..1, arcsin (min 1 (c / √(1 - t²))) = (π / 2) * min c 1` for `c ≥ 0`. -/
theorem sr_arcsin_integral {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..1, Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
      (Real.pi / 2) * min c 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp
  rcases le_or_gt 1 c with hc1 | hc1
  · -- `c ≥ 1`: on `(0, 1)`, `c / √(1 - t²) ≥ 1`, so integrand is `π / 2`.
    rw [min_eq_right hc1, mul_one]
    have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) = Real.pi / 2 := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hst_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hst_le : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [ht.1])
      have hge1 : 1 ≤ c / Real.sqrt (1 - t ^ 2) := by
        rw [one_le_div hst_pos]; linarith
      rw [min_eq_left hge1, Real.arcsin_one]
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) = Real.pi / 2 := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact hcongr t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    simp
  · -- `0 < c < 1`: split at `t0 = √(1 - c²) ∈ (0, 1)`.
    rw [min_eq_left hc1.le]
    set t0 := Real.sqrt (1 - c ^ 2)
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
    have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr h1c2
    have ht0_lt1 : t0 < 1 := by
      calc t0 = Real.sqrt (1 - c ^ 2) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1c2.le (by nlinarith)
        _ = 1 := Real.sqrt_one
    have heq1 : ∀ t ∈ Set.uIcc (0 : ℝ) t0,
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
          Real.arcsin (c / Real.sqrt (1 - t ^ 2)) := by
      intro t ht
      rw [Set.uIcc_of_le ht0_pos.le] at ht
      have h1t : c ^ 2 ≤ 1 - t ^ 2 := by
        have : t ^ 2 ≤ 1 - c ^ 2 := by
          have := sq_le_sq' (by linarith [ht.1]) ht.2
          rwa [Real.sq_sqrt h1c2.le] at this
        linarith
      have hst : c ≤ Real.sqrt (1 - t ^ 2) := by
        calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
          _ ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_le_sqrt h1t
      have hst_pos : 0 < Real.sqrt (1 - t ^ 2) := lt_of_lt_of_le hc0 hst
      rw [min_eq_right ((div_le_one hst_pos).mpr hst)]
    have hcont_f : ContinuousOn (fun t => Real.arcsin (c / Real.sqrt (1 - t ^ 2))) (Set.Icc 0 t0) := by
      apply ContinuousOn.comp Real.continuous_arcsin.continuousOn _ (fun _ _ => Set.mem_univ _)
      apply ContinuousOn.div continuousOn_const
      · exact ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2))
      · intro t ht
        have : t ^ 2 ≤ 1 - c ^ 2 := by
          have := sq_le_sq' (by linarith [ht.1]) ht.2
          rwa [Real.sq_sqrt h1c2.le] at this
        exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
    have hintble1 : IntervalIntegrable (fun t => Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))))
        volume 0 t0 :=
      (hcont_f.intervalIntegrable_of_Icc ht0_pos.le).congr (fun t ht =>
        (heq1 t (Set.uIoc_subset_uIcc ht)).symm)
    have hint1 : ∫ t in (0 : ℝ)..t0, Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
        (t0 + c - 1) * (Real.pi / 2) := by
      rw [intervalIntegral.integral_congr heq1]
      have hcont_F : ContinuousOn (srArcsinAntideriv c) (Set.Icc 0 t0) := by
        unfold srArcsinAntideriv
        refine ((continuousOn_id.mul hcont_f).add ?_).sub ?_
        · exact continuousOn_const.mul (Real.continuous_arcsin.continuousOn.comp
            (continuousOn_id.div_const _) (fun _ _ => Set.mem_univ _))
        · apply Real.continuous_arcsin.continuousOn.comp _ (fun _ _ => Set.mem_univ _)
          apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          · exact continuousOn_const.mul (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2)))
          · intro t ht
            have : t ^ 2 ≤ 1 - c ^ 2 := by
              have := sq_le_sq' (by linarith [ht.1]) ht.2
              rwa [Real.sq_sqrt h1c2.le] at this
            exact (mul_pos ht0_pos (Real.sqrt_pos.mpr (by nlinarith))).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0_pos.le hcont_F
        (fun t ht => srArcsinAntideriv_hasDerivAt hc0 hc1 ht.1 ht.2)
        (hcont_f.intervalIntegrable_of_Icc ht0_pos.le)
      rw [hftc]
      have hF0 : srArcsinAntideriv c 0 = 0 := by simp [srArcsinAntideriv]
      have hst0 : Real.sqrt (1 - t0 ^ 2) = c := by
        rw [Real.sq_sqrt h1c2.le, show 1 - (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc0.le]
      have hFt0 : srArcsinAntideriv c t0 = (t0 + c - 1) * (Real.pi / 2) := by
        simp only [srArcsinAntideriv, hst0]
        rw [div_self hc0.ne', div_self ht0_pos.ne',
          show c * t0 / (t0 * c) = 1 by field_simp [hc0.ne', ht0_pos.ne'], Real.arcsin_one]
        ring
      rw [hF0, hFt0, sub_zero]
    have hae2 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc t0 1 →
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) = Real.pi / 2 := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le ht0_lt1.le] at hmem
      have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht1
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, ht0_pos, ht_lt1]
      have hst_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hst_le : Real.sqrt (1 - t ^ 2) ≤ c := by
        have hsq : 1 - t ^ 2 ≤ c ^ 2 := by
          have : 1 - c ^ 2 ≤ t ^ 2 := by
            have := sq_le_sq' (by linarith [hmem.1, ht0_pos]) hmem.1.le
            rwa [Real.sq_sqrt h1c2.le] at this
          linarith
        calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsq
          _ = c := Real.sqrt_sq hc0.le
      rw [min_eq_left ((one_le_div hst_pos).mpr hst_le), Real.arcsin_one]
    have hintble2 : IntervalIntegrable (fun t => Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))))
        volume t0 1 :=
      intervalIntegrable_const.congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae2] with t ht h
        exact (h ht).symm)
    have hint2 : ∫ t in t0..1, Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
        (1 - t0) * (Real.pi / 2) := by
      rw [intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hintble1 hintble2, hint1, hint2]
    ring

end ArcsinIntegral

/-! ## §3c. Angular relaxation (3) and two linear inequalities (4) -/

section AngularRelaxation

/-- The angular integral `φ = (z / π) ∫₀¹ (θ₀(t) - θ₂(t)) dt` (`contacts.md` §3 (2)). -/
noncomputable def srPhi (l0 l1 l2 z : ℝ) : ℝ :=
  (z / Real.pi) *
    ∫ t in (0 : ℝ)..1,
      (srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
       srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))

set_option maxHeartbeats 1600000 in
/-- **Angular relaxation (3)** (`contacts.md` §3 lines 153–177):
for `0 < z ≤ l₁ ≤ S`, `m_* ≤ min l₀ l₂`, `S < 2 m_*`, `I = √(1 - S² / (4 m_*²))`,
`a₀ = 2 z I / (π S)`, `U_* = π / (2 I²)`, `q = l₁ / S`, `y = l₀ - l₂`,
assuming the modified side lengths `(A_t, B_t, J_t)` satisfy the triangle inequality on `(0, 1)`:
`sign(φ) = sign(y)` and `a₀ |y| ≤ q |φ| ≤ U_* a₀ |y|`. -/
theorem sr_angular_relaxation
    (l0 l1 l2 z S m_ : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) :
    let I := Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))
    let a0 := 2 * z * I / (Real.pi * S)
    let U_ := Real.pi / (2 * I ^ 2)
    let q := l1 / S
    let y := l0 - l2
    let φ := srPhi l0 l1 l2 z
    (0 ≤ y → 0 ≤ φ) ∧ (y ≤ 0 → φ ≤ 0) ∧
    a0 * |y| ≤ q * |φ| ∧ q * |φ| ≤ U_ * a0 * |y| := by
  intro I a0 U_ q y φ
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hm : 0 < m_ := by linarith
  have hl0 : 0 < l0 := lt_of_lt_of_le hm hm0
  have hl2 : 0 < l2 := lt_of_lt_of_le hm hm2
  have hI2 : 0 < 1 - S ^ 2 / (4 * m_ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hI : 0 < I := Real.sqrt_pos.mpr hI2
  have hIsq : I ^ 2 = 1 - S ^ 2 / (4 * m_ ^ 2) := Real.sq_sqrt hI2.le
  set f : ℝ → ℝ := fun t =>
    srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
    srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
  -- Pointwise bounds on `t ∈ (0, 1)`.
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (0 ≤ y → 0 ≤ f t) ∧ (y ≤ 0 → f t ≤ 0) ∧
      2 * I * |y| / l1 ≤ |f t| ∧
      |f t| ≤ 2 * Real.arcsin (min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2))) := by
    intro t ht
    set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
    set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
    set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hz, hzl1]) ht2_nn
    have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm0, hSm, hzl1, hl1S, hzt]
    have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm2, hSm, hzl1, hl1S, hzt]
    have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
      have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by nlinarith [sq_pos_of_pos hl1]
      linarith
    have hA : 0 < At := Real.sqrt_pos.mpr hA2
    have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
    have hJ : 0 < Jt := Real.sqrt_pos.mpr hJ2
    obtain ⟨ht1, ht2'⟩ := htri t ht
    have hsign := sr_angle_sign At Bt Jt hA hB hJ ht1 ht2'
    have hA_le_l0 : At ≤ l0 := Real.sqrt_le_iff.mpr ⟨hl0.le, by nlinarith⟩
    have hB_le_l2 : Bt ≤ l2 := Real.sqrt_le_iff.mpr ⟨hl2.le, by nlinarith⟩
    have hJ_le_l1 : Jt ≤ l1 := Real.sqrt_le_iff.mpr ⟨hl1.le, by nlinarith⟩
    have hJ_ge : l1 * Real.sqrt (1 - t ^ 2) ≤ Jt := by
      have : l1 ^ 2 * (1 - t ^ 2) ≤ l1 ^ 2 - t ^ 2 * z ^ 2 := by linarith
      calc l1 * Real.sqrt (1 - t ^ 2) = Real.sqrt (l1 ^ 2 * (1 - t ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl1.le]
        _ ≤ Jt := Real.sqrt_le_sqrt this
    have hA_ge_I : I * l0 ≤ At := by
      have : I ^ 2 * l0 ^ 2 ≤ l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [hIsq]
        have h1 : S ^ 2 / (4 * m_ ^ 2) * l0 ^ 2 ≥ S ^ 2 / 4 := by
          have : m_ ^ 2 ≤ l0 ^ 2 := by nlinarith
          have : 1 ≤ l0 ^ 2 / m_ ^ 2 := (one_le_div (sq_pos_of_pos hm)).mpr this
          have hS2 : 0 ≤ S ^ 2 / 4 := by positivity
          have : S ^ 2 / (4 * m_ ^ 2) * l0 ^ 2 = (S ^ 2 / 4) * (l0 ^ 2 / m_ ^ 2) := by ring
          nlinarith
        nlinarith [hzl1, hl1S, ht2]
      calc I * l0 = Real.sqrt (I ^ 2 * l0 ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hI.le, Real.sqrt_sq hl0.le]
        _ ≤ At := Real.sqrt_le_sqrt this
    have hB_ge_I : I * l2 ≤ Bt := by
      have : I ^ 2 * l2 ^ 2 ≤ l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [hIsq]
        have h1 : S ^ 2 / (4 * m_ ^ 2) * l2 ^ 2 ≥ S ^ 2 / 4 := by
          have : m_ ^ 2 ≤ l2 ^ 2 := by nlinarith
          have : 1 ≤ l2 ^ 2 / m_ ^ 2 := (one_le_div (sq_pos_of_pos hm)).mpr this
          have : S ^ 2 / (4 * m_ ^ 2) * l2 ^ 2 = (S ^ 2 / 4) * (l2 ^ 2 / m_ ^ 2) := by ring
          nlinarith [show (0 : ℝ) ≤ S ^ 2 / 4 by positivity]
        nlinarith [hzl1, hl1S, ht2]
      calc I * l2 = Real.sqrt (I ^ 2 * l2 ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hI.le, Real.sqrt_sq hl2.le]
        _ ≤ Bt := Real.sqrt_le_sqrt this
    -- `At - Bt = y * (l0 + l2) / (At + Bt)` so `|y| ≤ |At - Bt| ≤ |y| / I`.
    have hAB_id : (At - Bt) * (At + Bt) = y * (l0 + l2) := by
      have : At ^ 2 - Bt ^ 2 = l0 ^ 2 - l2 ^ 2 := by
        rw [Real.sq_sqrt hA2.le, Real.sq_sqrt hB2.le]; ring
      nlinarith
    have hAB_ge : |y| ≤ |At - Bt| := by
      have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
        have := congrArg abs hAB_id
        rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
      nlinarith [abs_nonneg (At - Bt)]
    have hAB_le : |At - Bt| ≤ |y| / I := by
      rw [le_div_iff₀ hI]
      have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
        have := congrArg abs hAB_id
        rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
      have h2 : I * (l0 + l2) ≤ At + Bt := by linarith
      have h3 : |At - Bt| * (I * (l0 + l2)) ≤ |y| * (l0 + l2) := by nlinarith [abs_nonneg (At - Bt)]
      nlinarith [add_pos hl0 hl2]
    -- `Jt² / (4 At Bt) ≤ S² / (4 m_²)`
    have hrad_ge : I ≤ Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) := by
      have h4AB : 4 * m_ ^ 2 - t ^ 2 * z ^ 2 ≤ 4 * At * Bt := by
        have h1 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
        have h2 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
        have h3 : 0 < m_ ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hSm, hzl1, hl1S, ht2]
        have h4 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ At := Real.sqrt_le_sqrt h1
        have h5 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ Bt := Real.sqrt_le_sqrt h2
        have h6 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ At * Bt := by
          calc m_ ^ 2 - t ^ 2 * z ^ 2 / 4
              = Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) * Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) :=
                (Real.mul_self_sqrt h3.le).symm
            _ ≤ At * Bt := mul_le_mul h4 h5 (Real.sqrt_nonneg _) hA.le
        linarith
      have hJt2 : Jt ^ 2 ≤ S ^ 2 - t ^ 2 * z ^ 2 := by rw [Real.sq_sqrt hJ2.le]; nlinarith
      have hquot : Jt ^ 2 / (4 * At * Bt) ≤ S ^ 2 / (4 * m_ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hgap : 0 ≤ (4 * m_ ^ 2 - S ^ 2) * (t ^ 2 * z ^ 2) :=
          mul_nonneg (by nlinarith [hSm, hS, hm]) (mul_nonneg ht2_nn (sq_nonneg z))
        have hstep : (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) ≤ S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) := by
          linarith
        have h1 : Jt ^ 2 * (4 * m_ ^ 2) ≤ (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) :=
          mul_le_mul_of_nonneg_right hJt2 (by positivity)
        have h2 : S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) ≤ S ^ 2 * (4 * At * Bt) :=
          mul_le_mul_of_nonneg_left h4AB (sq_nonneg S)
        linarith only [h1, hstep, h2]
      have hsub : 1 - S ^ 2 / (4 * m_ ^ 2) ≤ 1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) := by
        have : (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) ≤ Jt ^ 2 / (4 * At * Bt) :=
          div_le_div_of_nonneg_right (by linarith only [sq_nonneg (At - Bt)]) (by positivity)
        linarith only [hquot, this]
      exact Real.sqrt_le_sqrt hsub
    have hhalf := sr_half_angle_sin At Bt Jt hA hB hJ ht1 ht2'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hy
      have hBA : Bt ≤ At := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
      have := hsign.2 hBA
      change 0 ≤ srAngle At Bt Jt - srAngle Bt At Jt
      linarith only [this]
    · intro hy
      have hAB : At ≤ Bt := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
      have := hsign.1 hAB
      change srAngle At Bt Jt - srAngle Bt At Jt ≤ 0
      linarith only [this]
    · -- Lower bound `|f t| ≥ 2 sin(|f t| / 2) ≥ 2 (|y| / l1) I`.
      change 2 * I * |y| / l1 ≤ |srAngle At Bt Jt - srAngle Bt At Jt|
      have hsin_le : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤
          |srAngle At Bt Jt - srAngle Bt At Jt| / 2 := Real.sin_le (by positivity)
      have hlb : (|y| / l1) * I ≤
          (|At - Bt| / Jt) * Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) := by
        apply mul_le_mul _ hrad_ge hI.le (div_nonneg (abs_nonneg _) hJ.le)
        calc |y| / l1 ≤ |At - Bt| / l1 := div_le_div_of_nonneg_right hAB_ge hl1.le
          _ ≤ |At - Bt| / Jt := div_le_div_of_nonneg_left (abs_nonneg _) hJ hJ_le_l1
      have hmid : 2 * ((|y| / l1) * I) ≤ |srAngle At Bt Jt - srAngle Bt At Jt| := by
        linarith only [hhalf, hsin_le, hlb]
      have heq : 2 * I * |y| / l1 = 2 * ((|y| / l1) * I) := by ring
      linarith only [hmid, heq]
    · -- Upper bound `|f t| ≤ 2 arcsin (min 1 ((|y| / (I * l1)) / √(1 - t²)))`.
      change |srAngle At Bt Jt - srAngle Bt At Jt| ≤
        2 * Real.arcsin (min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2)))
      have hrad_le1 : Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) ≤ 1 := by
        apply Real.sqrt_le_one.mpr
        have : 0 ≤ (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) := by
          apply div_nonneg _ (by positivity)
          have h1 := abs_le.mp ht1
          have h2 : (At - Bt) ^ 2 ≤ Jt ^ 2 := sq_le_sq' (by linarith only [h1.1]) h1.2
          linarith only [h2]
        linarith only [this]
      have hsin_ub1 : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤ 1 := Real.sin_le_one _
      have hsin_ub2 : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤
          (|y| / (I * l1)) / Real.sqrt (1 - t ^ 2) := by
        have h1 : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤ |At - Bt| / Jt := by
          rw [hhalf]; exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hJ.le) hrad_le1
        have hst : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by linarith only [ht2])
        calc Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤ |At - Bt| / Jt := h1
          _ ≤ (|y| / I) / (l1 * Real.sqrt (1 - t ^ 2)) :=
              div_le_div₀ (by positivity) hAB_le (mul_pos hl1 hst) hJ_ge
          _ = (|y| / (I * l1)) / Real.sqrt (1 - t ^ 2) := by field_simp
      have hsin_min : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤
          min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2)) :=
        le_min hsin_ub1 hsin_ub2
      have hf_le_pi : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤ Real.pi / 2 := by
        have h0 := srAngle_mem_Icc At Bt Jt
        have h2 := srAngle_mem_Icc Bt At Jt
        have : |srAngle At Bt Jt - srAngle Bt At Jt| ≤ Real.pi := by
          rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
        linarith only [this]
      have harcsin : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤
          Real.arcsin (min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2))) := by
        have h1 := Real.arcsin_le_arcsin hsin_min
        rwa [Real.arcsin_sin (by linarith only [abs_nonneg (srAngle At Bt Jt - srAngle Bt At Jt), Real.pi_pos]) hf_le_pi] at h1
      linarith only [harcsin]
  have hmeas_f : Measurable f := by
    have h1 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    have h2 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    exact h1.sub h2
  have hint_f : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (C := Real.pi) (hs := measure_Ioc_lt_top.ne))
      hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have h0 := srAngle_mem_Icc (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    have h2 := srAngle_mem_Icc (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
  have hae_Ioo : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  have hae_Icc : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hne0.and hne1)] with t ht h01
    exact ⟨lt_of_le_of_ne ht.1 h01.1.symm, lt_of_le_of_ne ht.2 h01.2⟩
  have hsign_pos : 0 ≤ y → 0 ≤ φ := by
    intro hy
    refine mul_nonneg (div_nonneg hz.le Real.pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
      filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
  have hsign_neg : y ≤ 0 → φ ≤ 0 := by
    intro hy
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hz.le Real.pi_pos.le) ?_
    have hneg : 0 ≤ ∫ t in (0 : ℝ)..1, -f t :=
      intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
        filter_upwards [hae_Icc] with t ht; exact neg_nonneg.mpr ((hpt t ht).2.1 hy))
    rw [intervalIntegral.integral_neg] at hneg
    linarith only [hneg]
  have habs_int : |∫ t in (0 : ℝ)..1, f t| = ∫ t in (0 : ℝ)..1, |f t| := by
    rcases le_total 0 y with hy | hy
    · have hge : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
        intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
          filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
      rw [abs_of_nonneg hge]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae_Ioo] with t hoo hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact (abs_of_nonneg ((hpt t (hoo hmem)).1 hy)).symm
    · have hneg : 0 ≤ ∫ t in (0 : ℝ)..1, -f t :=
        intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
          filter_upwards [hae_Icc] with t ht; exact neg_nonneg.mpr ((hpt t ht).2.1 hy))
      rw [intervalIntegral.integral_neg] at hneg
      rw [abs_of_nonpos (by linarith only [hneg]), ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae_Ioo] with t hoo hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact (abs_of_nonpos ((hpt t (hoo hmem)).2.1 hy)).symm
  have habs_phi : |φ| = (z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t| := by
    show |z / Real.pi * ∫ t in (0 : ℝ)..1, f t| = (z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t|
    rw [abs_mul, abs_of_pos (div_pos hz Real.pi_pos), habs_int]
  refine ⟨hsign_pos, hsign_neg, ?_, ?_⟩
  · have hlb_int : 2 * I * |y| / l1 ≤ ∫ t in (0 : ℝ)..1, |f t| := by
      have hc : ∫ t in (0 : ℝ)..1, (2 * I * |y| / l1) = 2 * I * |y| / l1 := by simp
      rw [← hc]
      apply intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const hint_f.abs
      filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2.2.1
    rw [habs_phi]
    have h1 : q * ((z / Real.pi) * (2 * I * |y| / l1)) ≤ q * ((z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlb_int (by positivity)) (by positivity)
    have h2 : q * ((z / Real.pi) * (2 * I * |y| / l1)) = a0 * |y| := by
      simp only [q, a0]; field_simp [hl1.ne', hS.ne', Real.pi_pos.ne']
    linarith only [h1, h2]
  · set c := |y| / (I * l1)
    have hc0 : 0 ≤ c := by positivity
    have hint_rhs : IntervalIntegrable (fun t => 2 * Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))))
        volume 0 1 := by
      refine IntervalIntegrable.const_mul ?_ 2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.mono' (integrableOn_const (C := Real.pi / 2) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · exact (Real.continuous_arcsin.measurable.comp
          (measurable_const.min (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin (min 1 (c / Real.sqrt (1 - t ^ 2)))],
               Real.arcsin_le_pi_div_two _⟩
    have hub_int : ∫ t in (0 : ℝ)..1, |f t| ≤ Real.pi * min c 1 := by
      have h1 : ∫ t in (0 : ℝ)..1, |f t| ≤
          ∫ t in (0 : ℝ)..1, 2 * Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) := by
        apply intervalIntegral.integral_mono_ae_restrict zero_le_one hint_f.abs hint_rhs
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2.2.2
      rw [intervalIntegral.integral_const_mul, sr_arcsin_integral hc0] at h1
      linarith only [h1]
    have hub_c : ∫ t in (0 : ℝ)..1, |f t| ≤ Real.pi * c :=
      hub_int.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le)
    rw [habs_phi]
    have h1 : q * ((z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t|) ≤ q * ((z / Real.pi) * (Real.pi * c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub_c (by positivity)) (by positivity)
    have h2 : q * ((z / Real.pi) * (Real.pi * c)) = U_ * a0 * |y| := by
      simp only [q, c, U_, a0]; field_simp [hl1.ne', hS.ne', hI.ne', Real.pi_pos.ne']
    linarith only [h1, h2]

/-- **Two linear inequalities (4)** (`contacts.md` §3 lines 179–191):
from `Y ≥ 0`, `Y ≥ |φ - ζ|`, and the angular relaxation (3), we obtain (4) in both sign cases. -/
theorem sr_two_linear_ineq
    (Y φ ζ y q a0 a_ U_ Uhi d_ : ℝ)
    (hY0 : 0 ≤ Y) (hY : |φ - ζ| ≤ Y)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ha_0 : 0 < a_) (ha_le : a_ ≤ a0)
    (hU1 : 1 ≤ U_) (hUle : U_ ≤ Uhi) (hd0 : 0 < d_)
    (hsign_pos : 0 ≤ y → 0 ≤ φ) (hsign_neg : y ≤ 0 → φ ≤ 0)
    (hlo : a0 * |y| ≤ q * |φ|) (hhi : q * |φ| ≤ U_ * a0 * |y|) :
    ( -a0 * d_ ≤ ζ → a_ * (-y - d_ * q) ≤ Y ) ∧
    ( ζ < -a0 * d_ → a_ * (y + (d_ / Uhi) * q) ≤ Y ) := by
  have hUhi1 : 1 ≤ Uhi := hU1.trans hUle
  have hUhi0 : 0 < Uhi := lt_of_lt_of_le zero_lt_one hUhi1
  have ha0 : 0 < a0 := lt_of_lt_of_le ha_0 ha_le
  have hqY : q * Y ≤ Y := mul_le_of_le_one_left hY0 hq1
  constructor
  · intro hζ
    rcases le_or_gt (-y - d_ * q) 0 with hneg | hpos
    · have : a_ * (-y - d_ * q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_0.le hneg
      linarith
    · have hy_neg : y < 0 := by nlinarith [mul_pos hd0 hq0]
      have hφ_neg : φ ≤ 0 := hsign_neg hy_neg.le
      rw [abs_of_neg hy_neg, abs_of_nonpos hφ_neg] at hlo
      have h1 : ζ - φ ≤ Y := (neg_le_abs (φ - ζ)).trans hY |> fun h => by linarith
      have h2 : q * (ζ - φ) ≤ q * Y := mul_le_mul_of_nonneg_left h1 hq0.le
      have h3 : -a0 * d_ * q ≤ q * ζ := by nlinarith
      have h4 : a0 * (-y - d_ * q) ≤ Y := by nlinarith
      nlinarith
  · intro hζ
    rcases le_or_gt (y + (d_ / Uhi) * q) 0 with hneg | hpos
    · have : a_ * (y + (d_ / Uhi) * q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_0.le hneg
      linarith
    · have h1 : φ - ζ ≤ Y := (le_abs_self (φ - ζ)).trans hY
      have h2 : q * (φ - ζ) ≤ q * Y := mul_le_mul_of_nonneg_left h1 hq0.le
      have h3 : a0 * d_ * q ≤ q * (-ζ) := by nlinarith
      rcases le_total 0 y with hy_pos | hy_neg
      · have hφ_pos : 0 ≤ φ := hsign_pos hy_pos
        rw [abs_of_nonneg hy_pos, abs_of_nonneg hφ_pos] at hlo
        have h4 : d_ / Uhi ≤ d_ := div_le_self hd0.le hUhi1
        have h5 : a0 * (y + (d_ / Uhi) * q) ≤ Y := by nlinarith [mul_le_mul_of_nonneg_right h4 hq0.le]
        nlinarith
      · have hφ_neg : φ ≤ 0 := hsign_neg hy_neg
        rw [abs_of_nonpos hy_neg, abs_of_nonpos hφ_neg] at hhi
        have h4 : -(Uhi * a0 * (-y)) ≤ q * φ := by
          have ha0y : 0 ≤ a0 * (-y) := mul_nonneg ha0.le (by linarith)
          have : U_ * (a0 * (-y)) ≤ Uhi * (a0 * (-y)) := mul_le_mul_of_nonneg_right hUle ha0y
          linarith
        have h5 : Uhi * a0 * (y + (d_ / Uhi) * q) = Uhi * a0 * y + a0 * d_ * q := by
          field_simp [hUhi0.ne']
        have h6 : Uhi * a0 * (y + (d_ / Uhi) * q) ≤ Y := by linarith
        have ha0p : 0 < a0 * (y + (d_ / Uhi) * q) := mul_pos ha0 hpos
        have h7 : a0 * (y + (d_ / Uhi) * q) ≤ Uhi * a0 * (y + (d_ / Uhi) * q) := by
          have := mul_le_mul_of_nonneg_right hUhi1 ha0p.le
          linarith
        nlinarith

end AngularRelaxation

/-! ## §3d. Joint hemisphere comparison → `ζ` and cell contradiction -/

section HemisphereAndCell

/-- **Joint hemisphere comparison → common `ζ`** (`contacts.md` §3 lines 127–132, 146–149):
if for every pair of contacts `c₁, c₂` the positive hemisphere width `(l₀+l₁+l₂+φ)/4` of `c₁`
and the negative hemisphere width `(l₀+l₁+l₂-φ)/4` of `c₂` sum to at most `1`, then there
exists a single `ζ : ℝ` such that `|φ c - ζ| ≤ 2 - (l₀ c + l₁ c + l₂ c)` for all `c`. -/
theorem sr_zeta_of_hemisphere_pair {ι : Type*} [Nonempty ι]
    (l0 l1 l2 φ : ι → ℝ)
    (hpair : ∀ c1 c2 : ι,
      (l0 c1 + l1 c1 + l2 c1 + φ c1) / 4 + (l0 c2 + l1 c2 + l2 c2 - φ c2) / 4 ≤ 1) :
    ∃ ζ : ℝ, ∀ c : ι, |φ c - ζ| ≤ 2 - (l0 c + l1 c + l2 c) := by
  let S : Set ℝ := Set.range (fun c => φ c - (2 - (l0 c + l1 c + l2 c)))
  have hne : S.Nonempty := Set.range_nonempty _
  obtain ⟨c0⟩ := ‹Nonempty ι›
  have hbd : BddAbove S := by
    refine ⟨φ c0 + (2 - (l0 c0 + l1 c0 + l2 c0)), ?_⟩
    rintro _ ⟨c1, rfl⟩
    have := hpair c1 c0
    linarith
  refine ⟨sSup S, fun c => ?_⟩
  rw [abs_le]
  constructor
  · have hle : sSup S ≤ φ c + (2 - (l0 c + l1 c + l2 c)) := by
      apply csSup_le hne
      rintro _ ⟨c1, rfl⟩
      have := hpair c1 c
      linarith
    linarith
  · have hge : φ c - (2 - (l0 c + l1 c + l2 c)) ≤ sSup S :=
      le_csSup hbd ⟨c, rfl⟩
    linarith

/-- **Cell contradiction theorem** (`contacts.md` §2–4):
given a balanced second barycenter (`N = srBeta t n > 0`, `B · Y ≤ C'`),
a common hemisphere parameter `ζ`, and for each of the two sign alternatives (`σ = +1` when
`ζ ≥ -a₀ d_*`, `σ = -1` when `ζ < -a₀ d_*`) a triple of weights `W < 1` and Farkas multipliers
`d ≥ 0` separating `M Y ≥ b` from `B · Y ≤ C'`, we derive `False`. -/
theorem sr_contact_cell_contradiction
    (s t n D' E' d' B : Fin 3 → ℝ) (e C' ζ a0 d_ : ℝ)
    (he : 0 < e) (hC' : 0 ≤ C')
    (ht : ∀ a, 0 < t a) (hN : ∀ a, 0 < srBeta t n a)
    (hE' : ∀ a, E' a = s a ^ 2 - d' a ^ 2)
    (hd'0 : ∀ a, 0 ≤ d' a) (hd's : ∀ a, d' a ≤ s a)
    (hY0 : ∀ a, 0 ≤ srDivLoss t n D' E' e a)
    (hlam : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      0 ≤ srDivLoss t n D' E' e k - t i * t j * srBeta t n k * E' k)
    (hBY : ∑ a : Fin 3, B a * srDivLoss t n D' E' e a ≤ C')
    (hbranch : ∀ (W : Fin 3 → ℝ), (∀ a, W a < 1) →
      (∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
        ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d' j ∧ 0 ≤ q ∧ q ≤ d' i ∧
          ((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
          ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k) ≤
          ((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2 ∧
          1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
              (1 - W j) * srF (s j) e (t j) (s j - p) +
              (1 - W k) * srF (s k) e (t k) (s k - d' k)) →
      ∃ d : Fin 3 → ℝ, (∀ k, 0 ≤ d k) ∧
        let N := srBeta t n
        let G := e * t 0 * t 1 * t 2
        let b : Fin 3 → ℝ := fun k =>
          match k with
          | 0 => G * (W 1 * N 2 + W 2 * N 1)
          | 1 => G * (W 2 * N 0 + W 0 * N 2)
          | 2 => G * (W 0 * N 1 + W 1 * N 0)
        let M : Fin 3 → Fin 3 → ℝ := fun k a =>
          match k, a with
          | 0, 0 => max (2 - W 1 - W 2) (((W 1 - W 0) * N 2 + (W 2 - W 0) * N 1) / N 0)
          | 0, 1 => W 2 - W 1
          | 0, 2 => W 1 - W 2
          | 1, 0 => W 2 - W 0
          | 1, 1 => max (2 - W 2 - W 0) (((W 2 - W 1) * N 0 + (W 0 - W 1) * N 2) / N 1)
          | 1, 2 => W 0 - W 2
          | 2, 0 => W 1 - W 0
          | 2, 1 => W 0 - W 1
          | 2, 2 => max (2 - W 0 - W 1) (((W 0 - W 2) * N 1 + (W 1 - W 2) * N 0) / N 2)
        0 < ∑ k, d k * b k ∧
        ∀ a, C' * (∑ k, d k * M k a) < (∑ k, d k * b k) * B a)
    (hW_choice : ∃ W : Fin 3 → ℝ, (∀ a, W a < 1) ∧
      (∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
        ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d' j ∧ 0 ≤ q ∧ q ≤ d' i ∧
          ((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
          ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k) ≤
          ((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2 ∧
          1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
              (1 - W j) * srF (s j) e (t j) (s j - p) +
              (1 - W k) * srF (s k) e (t k) (s k - d' k))) :
    False := by
  let _ := (ζ, a0, d_)
  obtain ⟨W, hW, hch⟩ := hW_choice
  obtain ⟨d, hd0, hdb, hsep⟩ := hbranch W hW hch
  set N := srBeta t n
  set Y := srDivLoss t n D' E' e
  set G := e * t 0 * t 1 * t 2
  let b : Fin 3 → ℝ := fun k =>
    match k with
    | 0 => G * (W 1 * N 2 + W 2 * N 1)
    | 1 => G * (W 2 * N 0 + W 0 * N 2)
    | 2 => G * (W 0 * N 1 + W 1 * N 0)
  let M : Fin 3 → Fin 3 → ℝ := fun k a =>
    match k, a with
    | 0, 0 => max (2 - W 1 - W 2) (((W 1 - W 0) * N 2 + (W 2 - W 0) * N 1) / N 0)
    | 0, 1 => W 2 - W 1
    | 0, 2 => W 1 - W 2
    | 1, 0 => W 2 - W 0
    | 1, 1 => max (2 - W 2 - W 0) (((W 2 - W 1) * N 0 + (W 0 - W 1) * N 2) / N 1)
    | 1, 2 => W 0 - W 2
    | 2, 0 => W 1 - W 0
    | 2, 1 => W 0 - W 1
    | 2, 2 => max (2 - W 0 - W 1) (((W 0 - W 2) * N 1 + (W 1 - W 2) * N 0) / N 2)
  have hMY : ∀ k, b k ≤ ∑ a, M k a * Y a := by
    intro k; fin_cases k
    · obtain ⟨p, q, hp0, hp, hq0, hq, hB1, h5⟩ := hch 0 1 2 (by decide) (by decide) (by decide)
      have hret := sr_retained_side s t n D' E' d' W e p q 0 1 2 (by decide) (by decide) (by decide)
        he ht hN hW hE' hd'0 hd's hp0 hp hq0 hq (hlam 0 1 2 (by decide) (by decide) (by decide))
        hB1 h5
      simp only [Fin.sum_univ_three, b, M, N, Y, G] at hret ⊢; linarith
    · obtain ⟨p, q, hp0, hp, hq0, hq, hB1, h5⟩ := hch 1 2 0 (by decide) (by decide) (by decide)
      have hret := sr_retained_side s t n D' E' d' W e p q 1 2 0 (by decide) (by decide) (by decide)
        he ht hN hW hE' hd'0 hd's hp0 hp hq0 hq (hlam 1 2 0 (by decide) (by decide) (by decide))
        hB1 h5
      simp only [Fin.sum_univ_three, b, M, N, Y, G] at hret ⊢; linarith
    · obtain ⟨p, q, hp0, hp, hq0, hq, hB1, h5⟩ := hch 2 0 1 (by decide) (by decide) (by decide)
      have hret := sr_retained_side s t n D' E' d' W e p q 2 0 1 (by decide) (by decide) (by decide)
        he ht hN hW hE' hd'0 hd's hp0 hp hq0 hq (hlam 2 0 1 (by decide) (by decide) (by decide))
        hB1 h5
      simp only [Fin.sum_univ_three, b, M, N, Y, G] at hret ⊢; linarith
  exact sr_farkas_contradiction M b B Y d C' hC' hY0 hMY hBY hd0 hdb hsep

end HemisphereAndCell

end Modular
end APSPResearch
