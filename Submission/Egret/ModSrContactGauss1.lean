/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactGauss1 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGeom2
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.PolarCoord
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — 1D Gaussian Identity & 2D Orthant Probability (ModSrContactGauss1)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace ENNReal

section GaussianHemisphere1

theorem sr_int_x_exp_Ioi (c : ℝ) :
    ∫ x in Ioi c, x * Real.exp (-x ^ 2 / 2) = Real.exp (-c ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun t => -Real.exp (-t ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact ((hsq.neg).div_const 2).congr_deriv (by ring)
    exact ((h1.exp).neg).congr_deriv (by ring)
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have ht : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
      exact Tendsto.congr (fun t => by dsimp; ring) (tendsto_neg_atTop_atBot.comp ht)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi c) volume := by
    have hfull : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
      have h' : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
        refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only; simp only [Real.rpow_one]; congr 1; ring
      rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
      refine IntegrableOn.union ?_ (h'.congr_fun (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi)
      have hneg : IntegrableOn (fun x : ℝ => (-x) * Real.exp (-(-x) ^ 2 / 2)) (Iio 0) volume := by
        simpa using h'.comp_neg
      rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
      refine hneg.congr_fun (fun x hx => ?_) measurableSet_Iio
      dsimp only; rw [abs_of_neg hx, neg_sq]
    exact (hfull.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  linarith

/-- `∫₀^∞ exp(-a y²) dy = √(π / a) / 2` for `a > 0`. -/
theorem sr_int_exp_neg_mul_sq_Ioi {a : ℝ} (_ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-a * y ^ 2) = Real.sqrt (Real.pi / a) / 2 := by
  have h1 := integral_gaussian_Ioi a
  simpa only [div_eq_mul_inv, mul_comm] using h1

/-- **1D Gaussian identity** (Tonelli proof): for every `c ≥ 0`,
`∫ x in Ioi c, (x - c) * exp (-x² / 2) = 2 * ∫ t in 0..1, ∫ x in Ioi (c / √(1 - t²)), gaussianPDFReal 0 1 x`. -/
theorem sr_gauss_1d_id {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi c, (x - c) * Real.exp (-x ^ 2 / 2) =
      2 * ∫ t in (0 : ℝ)..1, ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x := by
  have hgauss_Ioi : ∀ b : ℝ, ∫ x in Ioi b, gaussianPDFReal 0 1 x =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Ioi b, Real.exp (-x ^ 2 / 2) := by
    intro b
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [one_div]
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only; congr 1; ring
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp only [sub_zero, zero_div]
    rw [sr_int_x_exp_Ioi 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    rw [hgauss_Ioi 0]
    have h0 : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
      have h := sr_int_exp_neg_mul_sq_Ioi (a := 1 / 2) (by norm_num)
      have heq : (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) = fun y : ℝ => Real.exp (-y ^ 2 / 2) := by
        funext y; congr 1; ring
      rw [heq] at h
      rw [h, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    rw [h0, intervalIntegral.integral_const, sub_zero, one_smul]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpi.ne']
  · -- Step 1: LHS = exp(-c²/2) - c * ∫_{Ioi c} exp(-x²/2).
    have hLHS : ∫ x in Ioi c, (x - c) * Real.exp (-x ^ 2 / 2) =
        Real.exp (-c ^ 2 / 2) - c * ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) := by
      have h1 : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi c) volume := by
        have hfull : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
          have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
          have h' : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
            refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
            dsimp only; simp only [Real.rpow_one]; congr 1; ring
          rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
          refine IntegrableOn.union ?_ (h'.congr_fun (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi)
          rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
          exact (by simpa using h'.comp_neg : IntegrableOn (fun x : ℝ => (-x) * Real.exp (-(-x) ^ 2 / 2)) (Iio 0) volume).congr_fun
            (fun x hx => by dsimp only; rw [abs_of_neg hx, neg_sq]) measurableSet_Iio
        exact (hfull.mono' (by fun_prop) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])).integrableOn
      have h2 : IntegrableOn (fun x : ℝ => c * Real.exp (-x ^ 2 / 2)) (Ioi c) volume :=
        (hint_exp.const_mul c).integrableOn
      have hsub : (fun x : ℝ => (x - c) * Real.exp (-x ^ 2 / 2)) =
          fun x => x * Real.exp (-x ^ 2 / 2) - c * Real.exp (-x ^ 2 / 2) := by funext x; ring
      rw [hsub, integral_sub h1 h2, sr_int_x_exp_Ioi, integral_const_mul]
    -- Step 2: Tonelli on (0, 1) × (c, ∞) gives RHS = (2 / √(2π)) * ∫_{Ioi c} exp(-x²/2) √(1 - c²/x²).
    have hTon1 : ∫ t in (0 : ℝ)..1, ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x =
        (1 / Real.sqrt (2 * Real.pi)) *
          ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) * Real.sqrt (1 - c ^ 2 / x ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      simp_rw [hgauss_Ioi]
      rw [integral_const_mul]
      congr 1
      let F : ℝ × ℝ → ℝ := fun p =>
        if c / Real.sqrt (1 - p.1 ^ 2) < p.2 then Real.exp (-p.2 ^ 2 / 2) else 0
      have hF_meas : Measurable F := by
        apply Measurable.ite
        · exact measurableSet_lt (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_fst.pow_const 2))))
            measurable_snd
        · exact Real.continuous_exp.measurable.comp ((measurable_snd.pow_const 2).neg.div_const 2)
        · exact measurable_const
      have hF_int : Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi c))) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-p.2 ^ 2 / 2))
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi c))) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mul_prod hint_exp.integrableOn
        refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        simp only [F, one_mul, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_pos (Real.exp_pos _)]
        · rw [abs_zero]; exact (Real.exp_pos _).le
      have hswap := integral_integral_swap (f := fun t x => F (t, x)) hF_int
      have hL : ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ioi c, F (t, x) =
          ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), Real.exp (-x ^ 2 / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hst : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [ht.1])
        have hsub : c ≤ c / Real.sqrt (1 - t ^ 2) :=
          le_div_iff₀ (Real.sqrt_pos.mpr h1t) |>.mpr (mul_le_of_le_one_right hc0.le hst)
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : c / Real.sqrt (1 - t ^ 2) < x
        · simp [F, hx, lt_of_le_of_lt hsub hx]
        · simp [F, hx]
      have hR : ∫ x in Ioi c, ∫ t in Ioo (0 : ℝ) 1, F (t, x) =
          ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) * Real.sqrt (1 - c ^ 2 / x ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := lt_trans hc0 hx
        have hcx : 0 < 1 - c ^ 2 / x ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hx0)]; nlinarith [hx.out, hc0]
        set b := Real.sqrt (1 - c ^ 2 / x ^ 2)
        have hb0 : 0 < b := Real.sqrt_pos.mpr hcx
        have hb1 : b < 1 := by
          calc b = Real.sqrt (1 - c ^ 2 / x ^ 2) := rfl
            _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hcx.le (by
                have : 0 < c ^ 2 / x ^ 2 := div_pos (sq_pos_of_pos hc0) (sq_pos_of_pos hx0)
                linarith)
            _ = 1 := Real.sqrt_one
        have heq : ∀ t ∈ Ioo (0 : ℝ) 1,
            F (t, x) = (Ioo (0 : ℝ) b).indicator (fun _ => Real.exp (-x ^ 2 / 2)) t := by
          intro t ht
          have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hiff : c / Real.sqrt (1 - t ^ 2) < x ↔ t < b := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1t)]
            constructor
            · intro h
              have hsq : c ^ 2 < x ^ 2 * (1 - t ^ 2) := by
                have := sq_lt_sq' (by nlinarith [hc0, hx0, Real.sqrt_pos.mpr h1t]) h
                rwa [mul_pow, Real.sq_sqrt h1t.le] at this
              have ht2 : t ^ 2 < 1 - c ^ 2 / x ^ 2 := by
                have hdiv : c ^ 2 / x ^ 2 < 1 - t ^ 2 := by
                  rw [div_lt_iff₀ (sq_pos_of_pos hx0)]; linarith
                linarith
              calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.1.le).symm
                _ < Real.sqrt (1 - c ^ 2 / x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) ht2
            · intro h
              have ht2 : t ^ 2 < 1 - c ^ 2 / x ^ 2 := by
                have := sq_lt_sq' (by linarith [ht.1, hb0]) h
                rwa [Real.sq_sqrt hcx.le] at this
              have hsq : c ^ 2 < x ^ 2 * (1 - t ^ 2) := by
                have h1 : c ^ 2 / x ^ 2 < 1 - t ^ 2 := by linarith
                rwa [div_lt_iff₀ (sq_pos_of_pos hx0), mul_comm] at h1
              calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
                _ < Real.sqrt (x ^ 2 * (1 - t ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
                _ = x * Real.sqrt (1 - t ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx0.le]
          simp only [F, hiff, Set.indicator_apply, Set.mem_Ioo, ht.1, true_and]
        rw [setIntegral_congr_fun measurableSet_Ioo heq,
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (Ioo_subset_Ioo le_rfl hb1.le),
          setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
          sub_zero, smul_eq_mul, mul_comm]
      rw [← hL, hswap, hR]
    -- Step 3: Substitute `x = √(c² + y²)` on `(0, ∞)`.
    have hSub1 : ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) * Real.sqrt (1 - c ^ 2 / x ^ 2) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)) := by
      let g : ℝ → ℝ := fun y => Real.sqrt (c ^ 2 + y ^ 2)
      have hg_img : g '' Ioi (0 : ℝ) = Ioi c := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
            _ < Real.sqrt (c ^ 2 + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hy.out])
        · intro hx
          refine ⟨Real.sqrt (x ^ 2 - c ^ 2), Real.sqrt_pos.mpr (by nlinarith [hx.out, hc0]), ?_⟩
          dsimp only [g]
          rw [Real.sq_sqrt (by nlinarith [hx.out, hc0] : 0 ≤ x ^ 2 - c ^ 2),
            add_sub_cancel, Real.sqrt_sq (lt_trans hc0 hx.out).le]
      have hg_inj : InjOn g (Ioi (0 : ℝ)) := fun y1 hy1 y2 hy2 heq => by
        have hsq := congrArg (· ^ 2) heq
        simp only [g, Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + y1 ^ 2),
          Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + y2 ^ 2)] at hsq
        nlinarith [hy1.out, hy2.out]
      have hg_deriv : ∀ y ∈ Ioi (0 : ℝ),
          HasDerivWithinAt g (y / Real.sqrt (c ^ 2 + y ^ 2)) (Ioi 0) y := fun y _ => by
        have h1 : HasDerivAt (fun t : ℝ => c ^ 2 + t ^ 2) (0 + 2 * y ^ (2 - 1)) y :=
          (hasDerivAt_const y (c ^ 2)).add (hasDerivAt_pow 2 y)
        have h2 := h1.sqrt (by positivity : c ^ 2 + y ^ 2 ≠ 0)
        refine h2.hasDerivWithinAt.congr_deriv ?_; ring
      rw [← hg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := hy
      have hcy : 0 < c ^ 2 + y ^ 2 := by positivity
      have hsq : Real.sqrt (c ^ 2 + y ^ 2) ^ 2 = c ^ 2 + y ^ 2 := Real.sq_sqrt hcy.le
      have habs : |y / Real.sqrt (c ^ 2 + y ^ 2)| = y / Real.sqrt (c ^ 2 + y ^ 2) :=
        abs_of_pos (div_pos hy0 (Real.sqrt_pos.mpr hcy))
      have hrad : Real.sqrt (1 - c ^ 2 / Real.sqrt (c ^ 2 + y ^ 2) ^ 2) =
          y / Real.sqrt (c ^ 2 + y ^ 2) := by
        rw [hsq, show 1 - c ^ 2 / (c ^ 2 + y ^ 2) = y ^ 2 / (c ^ 2 + y ^ 2) by field_simp; ring,
          Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy0.le]
      dsimp only [g]
      rw [smul_eq_mul, habs, hrad, hsq]
      calc y / Real.sqrt (c ^ 2 + y ^ 2) *
            (Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y / Real.sqrt (c ^ 2 + y ^ 2)))
          = Real.exp (-(c ^ 2 + y ^ 2) / 2) *
              ((y / Real.sqrt (c ^ 2 + y ^ 2)) * (y / Real.sqrt (c ^ 2 + y ^ 2))) := by ring
        _ = Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)) := by
            rw [div_mul_div_comm, ← sq, ← sq, hsq]
    -- Step 4: Evaluate the Laplace/Tonelli integral for `c² / (c² + y²)`.
    have hLap : ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2)) =
        c * Real.sqrt (Real.pi / 2) * ∫ u in Ioi c, Real.exp (-u ^ 2 / 2) := by
      let G : ℝ × ℝ → ℝ := fun p =>
        (c ^ 2 / 2) * Real.exp (-(1 + p.2) * (c ^ 2 + p.1 ^ 2) / 2)
      have hG_int : Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have h1 : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2 / 2)) (Ioi 0) volume := hint_exp.integrableOn
        have h2 : IntegrableOn (fun s : ℝ => (c ^ 2 / 2) * Real.exp (-(1 + s) * c ^ 2 / 2))
            (Ioi 0) volume := by
          have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(c ^ 2 / 2) * s)) (Ioi 0) volume :=
            integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hc0] : -(c ^ 2 / 2) < 0) 0
          refine IntegrableOn.congr_fun (hexp.const_mul ((c ^ 2 / 2) * Real.exp (-c ^ 2 / 2)))
            (fun s _ => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
        refine (h1.mul_prod h2).mono' (by unfold G; fun_prop) ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        simp only [G, Real.norm_eq_abs]
        rw [abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
        have hle : -(1 + p.2) * (c ^ 2 + p.1 ^ 2) / 2 ≤ -p.1 ^ 2 / 2 + -(1 + p.2) * c ^ 2 / 2 := by
          have : 0 ≤ p.2 * p.1 ^ 2 / 2 := by have := hp.2.out; positivity
          linarith
        calc (c ^ 2 / 2) * Real.exp (-(1 + p.2) * (c ^ 2 + p.1 ^ 2) / 2)
            ≤ (c ^ 2 / 2) * Real.exp (-p.1 ^ 2 / 2 + -(1 + p.2) * c ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
          _ = Real.exp (-p.1 ^ 2 / 2) * ((c ^ 2 / 2) * Real.exp (-(1 + p.2) * c ^ 2 / 2)) := by
              rw [Real.exp_add]; ring
      have hswap := integral_integral_swap (f := fun y s => G (y, s)) hG_int
      have hL : ∫ y in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (y, s) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        have hcy : 0 < (c ^ 2 + y ^ 2) / 2 := by positivity
        have hint_s : ∫ s in Ioi (0 : ℝ), Real.exp (-((c ^ 2 + y ^ 2) / 2) * s) =
            ((c ^ 2 + y ^ 2) / 2)⁻¹ := by
          have h := integral_exp_neg_mul_rpow zero_lt_one (by positivity : (0 : ℝ) < (c ^ 2 + y ^ 2) / 2)
          simp only [Real.rpow_one, div_one] at h
          rw [h, Real.rpow_neg_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one]
        have hGeq : ∀ s : ℝ, G (y, s) =
            ((c ^ 2 / 2) * Real.exp (-(c ^ 2 + y ^ 2) / 2)) *
              Real.exp (-((c ^ 2 + y ^ 2) / 2) * s) := fun s => by
          simp only [G]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        simp_rw [hGeq]
        rw [integral_const_mul, hint_s]
        field_simp
      have hR : ∫ s in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), G (y, s) =
          c * Real.sqrt (Real.pi / 2) * ∫ u in Ioi c, Real.exp (-u ^ 2 / 2) := by
        have hinner : ∫ s in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), G (y, s) =
            ∫ s in Ioi (0 : ℝ),
              (c ^ 2 / 2) * Real.exp (-(1 + s) * c ^ 2 / 2) *
                (Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have h1s : 0 < 1 + s := by linarith [hs.out]
          have hGeq : ∀ y : ℝ, G (y, s) =
              ((c ^ 2 / 2) * Real.exp (-(1 + s) * c ^ 2 / 2)) *
                Real.exp (-((1 + s) / 2) * y ^ 2) := fun y => by
            simp only [G]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          simp_rw [hGeq]
          rw [integral_const_mul, sr_int_exp_neg_mul_sq_Ioi (by positivity)]
          congr 1
          have hsq : Real.sqrt (Real.pi / ((1 + s) / 2)) / 2 =
              Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s) := by
            rw [show Real.pi / ((1 + s) / 2) = 4 * (Real.pi / 2) / (1 + s) by field_simp [h1s.ne']; ring,
              Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by norm_num]
            ring
          exact hsq
        rw [hinner]
        -- Substitute `u = c * √(1 + s)` on `s ∈ (0, ∞)`.
        let h : ℝ → ℝ := fun s => c * Real.sqrt (1 + s)
        have hh_img : h '' Ioi (0 : ℝ) = Ioi c := by
          ext u; constructor
          · rintro ⟨s, hs, rfl⟩
            have h1 : 1 < Real.sqrt (1 + s) :=
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ < Real.sqrt (1 + s) := Real.sqrt_lt_sqrt zero_le_one (by linarith [hs.out])
            show c < c * Real.sqrt (1 + s)
            nlinarith
          · intro hu
            refine ⟨u ^ 2 / c ^ 2 - 1, ?_, ?_⟩
            · rw [mem_Ioi, sub_pos, one_lt_div (sq_pos_of_pos hc0)]; nlinarith [hu.out, hc0]
            · simp only [h, add_sub_cancel, Real.sqrt_div (sq_nonneg u),
                Real.sqrt_sq (lt_trans hc0 hu).le, Real.sqrt_sq hc0.le]
              field_simp [hc0.ne']
        have hh_inj : InjOn h (Ioi (0 : ℝ)) := fun s1 hs1 s2 hs2 heq => by
          have h1 : Real.sqrt (1 + s1) = Real.sqrt (1 + s2) := mul_left_cancel₀ hc0.ne' heq
          have h2 := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (by linarith [hs1.out]), Real.sq_sqrt (by linarith [hs2.out])] at h2
          linarith
        have hh_deriv : ∀ s ∈ Ioi (0 : ℝ),
            HasDerivWithinAt h (c / (2 * Real.sqrt (1 + s))) (Ioi 0) s := fun s hs => by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
          have h2 := (h1.sqrt (by linarith [hs.out] : 1 + s ≠ 0)).const_mul c
          refine h2.hasDerivWithinAt.congr_deriv ?_; ring
        rw [← hh_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hh_deriv hh_inj,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h1s : 0 < 1 + s := by linarith [hs.out]
        have habs : |c / (2 * Real.sqrt (1 + s))| = c / (2 * Real.sqrt (1 + s)) :=
          abs_of_pos (div_pos hc0 (by positivity))
        simp only [h, smul_eq_mul, habs, mul_pow, Real.sq_sqrt h1s.le]
        have heq : -(c ^ 2 * (1 + s)) / 2 = -(1 + s) * c ^ 2 / 2 := by ring
        rw [heq]; ring
      rw [← hL, hswap, hR]
    -- Step 5: Combine Steps 1–4.
    have hSplit : ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)) =
        Real.exp (-c ^ 2 / 2) * Real.sqrt (Real.pi / 2) -
          c * Real.sqrt (Real.pi / 2) * ∫ u in Ioi c, Real.exp (-u ^ 2 / 2) := by
      have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-(c ^ 2 + y ^ 2) / 2)) (Ioi 0) volume := by
        refine (hint_exp.const_mul (Real.exp (-c ^ 2 / 2))).integrableOn.congr_fun
          (fun y _ => by dsimp only; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi
      have hint2 : IntegrableOn (fun y : ℝ => Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2)))
          (Ioi 0) volume := by
        refine hint1.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (by positivity))]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg y]))
      have heq : EqOn (fun y : ℝ => Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)))
          (fun y => Real.exp (-(c ^ 2 + y ^ 2) / 2) -
            Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2))) (Ioi 0) := fun y _ => by
        have hcy : c ^ 2 + y ^ 2 ≠ 0 := by positivity
        field_simp [hcy]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hint1 hint2, hLap]
      congr 1
      have h0 : ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) =
          Real.exp (-c ^ 2 / 2) * ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [← Real.exp_add]; congr 1; ring
      rw [h0]
      have hg0 : ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) = Real.sqrt (Real.pi / 2) := by
        have h := sr_int_exp_neg_mul_sq_Ioi (a := 1 / 2) (by norm_num)
        have heq' : (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) = fun y => Real.exp (-y ^ 2 / 2) := by
          funext y; congr 1; ring
        rw [heq'] at h
        rw [h, show Real.pi / (1 / 2 : ℝ) = 4 * (Real.pi / 2) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        ring
      rw [hg0]
    rw [hLHS, hTon1, hSub1, hSplit]
    have hsqrt : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show (2 : ℝ) * Real.pi = 4 * (Real.pi / 2) by ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [hsqrt]
    have hpos : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpos]

/-- Extension of `sr_gauss_1d_id` to all `c : ℝ` for `max (x - c) 0 - max (-x - c) 0`. -/
theorem sr_gauss_1d_max_diff (c : ℝ) :
    Real.sqrt (2 * Real.pi) *
      ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) ∂(gaussianReal 0 1) =
      2 * ∫ t in (0 : ℝ)..1, (gaussianReal 0 1 (Ioi (c / Real.sqrt (1 - t ^ 2)))).toReal := by
  have hmeas_Ioi : ∀ b : ℝ, (gaussianReal 0 1 (Ioi b)).toReal =
      ∫ x in Ioi b, gaussianPDFReal 0 1 x := fun b => by
    rw [gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg 0 1 x)]
  simp_rw [hmeas_Ioi]
  have hLHS_eq : Real.sqrt (2 * Real.pi) *
      ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) ∂(gaussianReal 0 1) =
      ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hx, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpi]
    · simp [Set.indicator_of_notMem hx]
  rw [hLHS_eq]
  rcases le_or_gt 0 c with hc | hc
  · have heq : ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) =
        ∫ x in Ioi c, (x - c) * Real.exp (-x ^ 2 / 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Set.indicator_apply, mem_Ioi]
      by_cases hxc : c < x
      · have hx0 : 0 < x := lt_of_le_of_lt hc hxc
        simp [hx0, hxc, max_eq_left (by linarith : (0 : ℝ) ≤ x - c),
          max_eq_right (by linarith : -x - c ≤ 0)]
      · by_cases hx0 : 0 < x
        · simp [hx0, hxc, max_eq_right (by linarith : x - c ≤ 0),
            max_eq_right (by linarith : -x - c ≤ 0)]
        · simp [hx0, hxc]
    rw [heq, sr_gauss_1d_id hc]
  · set d := -c with hd
    have hd0 : 0 < d := by linarith
    have heq : ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) =
        2 - ∫ x in Ioi d, (x - d) * Real.exp (-x ^ 2 / 2) := by
      have hsub : ∀ x ∈ Ioi (0 : ℝ),
          (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) =
            2 * (x * Real.exp (-x ^ 2 / 2)) -
              (Ioi d).indicator (fun t => (t - d) * Real.exp (-t ^ 2 / 2)) x := by
        intro x hx
        simp only [Set.indicator_apply, mem_Ioi]
        by_cases hxd : d < x
        · rw [ite_eq_left_iff.mpr (fun h => absurd hxd h), max_eq_left (by linarith [hx.out]), max_eq_right (by linarith)]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hxd), max_eq_left (by linarith [hx.out]), max_eq_left (by linarith)]; ring
      have hint1 : IntegrableOn (fun x : ℝ => 2 * (x * Real.exp (-x ^ 2 / 2))) (Ioi 0) volume := by
        have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
        refine (h.const_mul 2).integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only [Real.rpow_one]; ring_nf
      have hint2 : IntegrableOn ((Ioi d).indicator (fun t : ℝ => (t - d) * Real.exp (-t ^ 2 / 2)))
          (Ioi 0) volume := by
        have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Ioi d) volume := by
          have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
          exact (h.integrableOn.mono_set (Ioi_subset_Ioi hd0.le)).congr_fun
            (fun x _ => by simp only [Real.rpow_one]; congr 1; ring) measurableSet_Ioi
        have h2 : IntegrableOn (fun t : ℝ => d * Real.exp (-t ^ 2 / 2)) (Ioi d) volume :=
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (ae_of_all _ fun x => by congr 1; ring)).const_mul d |>.integrableOn
        have hsub' : IntegrableOn (fun t : ℝ => (t - d) * Real.exp (-t ^ 2 / 2)) (Ioi d) volume :=
          (h1.sub h2).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
        exact (hsub'.integrable_indicator measurableSet_Ioi).integrableOn
      rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_sub hint1 hint2,
        integral_const_mul, sr_int_x_exp_Ioi 0,
        setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi hd0.le)]
      norm_num
    have hsym : ∀ b : ℝ, ∫ x in Ioi (-b), gaussianPDFReal 0 1 x =
        1 - ∫ x in Ioi b, gaussianPDFReal 0 1 x := by
      intro b
      have htot : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
      have hint_pdf : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
      have hsplit : ∫ x : ℝ, gaussianPDFReal 0 1 x =
          (∫ x in Iic b, gaussianPDFReal 0 1 x) + ∫ x in Ioi b, gaussianPDFReal 0 1 x := by
        rw [← integral_add_compl measurableSet_Iic hint_pdf, compl_Iic]
      have hneg : ∫ x in Iic b, gaussianPDFReal 0 1 x = ∫ x in Ioi (-b), gaussianPDFReal 0 1 x := by
        have h := integral_comp_neg_Ioi (c := -b) (f := gaussianPDFReal 0 1)
        simp only [neg_neg] at h
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [gaussianPDFReal, sub_zero, neg_sq]
      linarith
    have hsym_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x =
          1 - ∫ x in Ioi (d / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x := fun t _ => by
      rw [show c / Real.sqrt (1 - t ^ 2) = -(d / Real.sqrt (1 - t ^ 2)) by simp only [d]; ring]
      exact hsym _
    have hint_rhs : IntervalIntegrable
        (fun t => ∫ x in Ioi (d / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · have hanti : Antitone (fun b : ℝ => (gaussianReal 0 1 (Ioi b)).toReal) :=
          fun a b hab => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hab))
        have hmeas : Measurable (fun t : ℝ => (gaussianReal 0 1 (Ioi (d / Real.sqrt (1 - t ^ 2)))).toReal) :=
          hanti.measurable.comp (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))
        exact hmeas.aestronglyMeasurable.congr (ae_of_all _ fun t => hmeas_Ioi _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
          (fun x _ => gaussianPDFReal_nonneg 0 1 x)), ← hmeas_Ioi]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [heq, sr_gauss_1d_id hd0.le, intervalIntegral.integral_congr hsym_t,
      intervalIntegral.integral_sub intervalIntegrable_const hint_rhs,
      intervalIntegral.integral_const]
    simp; ring

/-- Standard 3D Gaussian mapped by two orthonormal directions is `gaussianReal 0 1 × gaussianReal 0 1`. -/
theorem sr_stdGaussian_map_ortho2 {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun u => (⟪u, e₁⟫, ⟪u, e₂⟫)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (innerSL ℝ e₁).prod (innerSL ℝ e₂)
  have hL : (fun u : EuclideanSpace ℝ (Fin 3) => (⟪u, e₁⟫, ⟪u, e₂⟫)) = L := by
    ext u <;> simp [L, real_inner_comm]
  rw [hL]
  apply Measure.ext_of_charFunDual
  ext f
  set a := f (1, 0)
  set b := f (0, 1)
  have hf_eq : ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2 := fun p => by
    have : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]; simp [a, b, mul_comm]
  have hfL : ∀ u : EuclideanSpace ℝ (Fin 3), f (L u) = ⟪a • e₁ + b • e₂, u⟫ := fun u => by
    rw [hf_eq (L u), inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp [L, real_inner_comm]
  rw [charFunDual_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [hfL]
  have hcf : ∫ x, Complex.exp ((⟪a • e₁ + b • e₂, x⟫ : ℂ) * Complex.I)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin 3))) (a • e₁ + b • e₂) := by
    rw [charFun_apply]; congr 1; funext x; rw [real_inner_comm]
  rw [hcf, charFun_stdGaussian]
  have hnorm : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, h12]
    ring
  rw [show ((‖a • e₁ + b • e₂‖ : ℂ) ^ 2) = ((‖a • e₁ + b • e₂‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    hnorm, charFunDual_apply]
  have hprod : ∫ p : ℝ × ℝ, Complex.exp ((f p : ℂ) * Complex.I)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      (∫ x : ℝ, Complex.exp ((a * x : ℂ) * Complex.I) ∂gaussianReal 0 1) *
        (∫ y : ℝ, Complex.exp ((b * y : ℂ) * Complex.I) ∂gaussianReal 0 1) := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [hf_eq p, ← Complex.exp_add]; push_cast; ring_nf
  rw [hprod]
  have h1d : ∀ c : ℝ, ∫ x : ℝ, Complex.exp ((c * x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(c ^ 2 / 2)) := fun c => by
    have h := charFun_gaussianReal (μ := 0) (v := 1) c
    rw [charFun_apply_real] at h
    simpa [mul_comm] using h
  rw [h1d a, h1d b, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **2D Gaussian orthant probability** (polar coordinates): for nonzero `v₁, v₂ ∈ ℝ³`,
`ℙ_{u ~ N(0,I₃)}(⟪u, v₁⟫ ≥ 0 ∧ ⟪u, v₂⟫ ≥ 0) = (π - arccos(⟪v₁, v₂⟫ / (‖v₁‖ ‖v₂‖))) / (2π)`. -/
theorem sr_gaussian_orthant_prob {v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, v₁⟫ ∧ 0 ≤ ⟪u, v₂⟫}).toReal =
      (Real.pi - Real.arccos (⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖))) / (2 * Real.pi) := by
  have hn1 : 0 < ‖v₁‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖v₂‖ := norm_pos_iff.mpr h2
  set e₁ := ‖v₁‖⁻¹ • v₁
  have he1 : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hn1.ne']
  set u₂ := ‖v₂‖⁻¹ • v₂
  have hu2 : ‖u₂‖ = 1 := by simp [u₂, norm_smul, inv_mul_cancel₀ hn2.ne']
  set c := ⟪e₁, u₂⟫
  have hc_eq : c = ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖) := by
    simp only [c, e₁, u₂, real_inner_smul_left, real_inner_smul_right]; field_simp
  rw [← hc_eq]
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm e₁ u₂; rwa [he1, hu2, mul_one] at this
  set θ := Real.arccos c
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcos : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  set w := u₂ - c • e₁
  have hw_perp : ⟪e₁, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he1]; ring
  have hw_norm : ‖w‖ = Real.sin θ := by
    have hsq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hu2, norm_smul, he1, Real.norm_eq_abs, mul_one, sq_abs,
        real_inner_smul_right, show ⟪u₂, e₁⟫ = c from real_inner_comm _ _, Real.sin_sq, hcos]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
      (by norm_num : 2 ≠ 0)).mp hsq
  have hset : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, v₁⟫ ∧ 0 ≤ ⟪u, v₂⟫} =
      {u | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, u₂⟫} := by
    ext u; simp only [Set.mem_setOf_eq, e₁, u₂, real_inner_smul_right,
      mul_nonneg_iff_of_pos_left (inv_pos.mpr hn1),
      mul_nonneg_iff_of_pos_left (inv_pos.mpr hn2)]
  rw [hset]
  by_cases hw0 : w = 0
  · have hsin0 : Real.sin θ = 0 := by rw [← hw_norm, hw0, norm_zero]
    have hc1 : c = 1 ∨ c = -1 := by
      have := Real.sin_sq_add_cos_sq θ; rw [hsin0, hcos] at this
      rcases sq_eq_one_iff.mp (by linarith : c ^ 2 = 1) with h | h <;> [left; right] <;> exact h
    have hu2_eq : u₂ = c • e₁ := sub_eq_zero.mp hw0
    have hmap1 : (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (innerSL ℝ e₁) = gaussianReal 0 1 := by
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
      simp [he1]
    rcases hc1 with hc1 | hc1
    · simp only [θ, hc1, Real.arccos_one, sub_zero, hu2_eq, one_smul]
      rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_pos.ne']]
      have : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, e₁⟫} =
          (innerSL ℝ e₁) ⁻¹' Ici 0 := by ext u; simp [real_inner_comm]
      rw [this, ← Measure.map_apply (innerSL ℝ e₁).continuous.measurable measurableSet_Ici, hmap1,
        gaussianReal_apply_eq_integral _ one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => gaussianPDFReal_nonneg 0 1 x),
        ← setIntegral_congr_set Ioi_ae_eq_Ici]
      have h0 : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
        have h := sr_int_exp_neg_mul_sq_Ioi (a := 1 / 2) (by norm_num)
        rw [show (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) = fun y => Real.exp (-y ^ 2 / 2) from
          funext fun y => by congr 1; ring] at h
        rw [h, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      have hpdf : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x =
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, one_div]
      rw [hpdf, h0]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
    · simp only [θ, hc1, Real.arccos_neg_one, sub_self, zero_div, hu2_eq, neg_smul, one_smul]
      have : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, -e₁⟫} =
          (innerSL ℝ e₁) ⁻¹' {0} := by
        ext u; simp only [Set.mem_setOf_eq, mem_preimage, mem_singleton_iff, inner_neg_right,
          innerSL_apply_apply, real_inner_comm e₁]; constructor
        · intro h; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
      rw [this, ← Measure.map_apply (innerSL ℝ e₁).continuous.measurable (measurableSet_singleton 0),
        hmap1, gaussianReal_apply_eq_integral _ one_ne_zero,
        Measure.restrict_singleton, measure_singleton, zero_smul, integral_zero_measure,
        ENNReal.ofReal_zero, ENNReal.toReal_zero]
  · set e₂ := ‖w‖⁻¹ • w
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have he2 : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ hwn.ne']
    have hθlt : θ < Real.pi := by
      refine lt_of_le_of_ne hθpi fun h => ?_
      have : Real.sin θ = 0 := by rw [h, Real.sin_pi]
      linarith [hw_norm]
    have h12 : ⟪e₁, e₂⟫ = 0 := by simp [e₂, inner_smul_right, hw_perp]
    have hu2_eq : u₂ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
      simp only [e₂, hw_norm, smul_smul, mul_inv_cancel₀ (hw_norm ▸ hwn).ne', one_smul, w, hcos]
      abel
    let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ Real.cos θ * p.1 + Real.sin θ * p.2}
    have hS_meas : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
    have hpre : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, u₂⟫} =
        (fun u => (⟪u, e₁⟫, ⟪u, e₂⟫)) ⁻¹' S := by
      ext u; simp only [mem_ofPred_eq, mem_preimage, S, hu2_eq, inner_add_right,
        real_inner_smul_right]
    have hmap_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => (⟪u, e₁⟫, ⟪u, e₂⟫)) :=
      ((continuous_id.inner continuous_const).measurable).prodMk
        ((continuous_id.inner continuous_const).measurable)
    rw [hpre, ← Measure.map_apply hmap_meas hS_meas, sr_stdGaussian_map_ortho2 he1 he2 h12]
    -- Compute `((gaussianReal 0 1).prod (gaussianReal 0 1) S).toReal` in polar coordinates.
    have hprod_eq : (((gaussianReal 0 1).prod (gaussianReal 0 1)) S).toReal =
        ∫ p in S, (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
      change Measure.real ((gaussianReal 0 1).prod (gaussianReal 0 1)) S = _
      rw [← integral_indicator_one hS_meas, ← integral_indicator hS_meas]
      have hint_ind : Integrable (S.indicator (1 : ℝ × ℝ → ℝ))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        (integrable_const (1 : ℝ)).indicator hS_meas
      have hint_vol : Integrable (S.indicator (fun p : ℝ × ℝ =>
          (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) (volume.prod volume) := by
        have h1d : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
        refine (h1d.mul_prod h1d).indicator hS_meas |>.congr (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ S
        · simp only [Set.indicator_of_mem hp, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
          have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
            rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
          calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2))
              = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                  (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by ring
            _ = (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
                rw [hsq, ← Real.exp_add]; congr 2; ring
        · simp [Set.indicator_of_notMem hp]
      rw [integral_prod _ hint_ind, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        integral_prod _ hint_vol]
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hxy : (x, y) ∈ S
      · simp only [Set.indicator_of_mem hxy, Pi.one_apply, smul_eq_mul, mul_one,
          gaussianPDFReal, NNReal.coe_one, sub_zero]
        have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
          rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
            = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by ring
          _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
              rw [hsq, ← Real.exp_add]; congr 2; ring
      · simp [Set.indicator_of_notMem hxy]
    rw [hprod_eq, ← integral_indicator hS_meas, ← integral_comp_polarCoord_symm]
    have hpol : ∀ q : ℝ × ℝ, q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
        q.1 • S.indicator (fun p => (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
          (polarCoord.symm q) =
          (q.1 * Real.exp (-q.1 ^ 2 / 2)) *
            ((Icc (θ - Real.pi / 2) (Real.pi / 2)).indicator (fun _ => (2 * Real.pi)⁻¹) q.2) := by
      intro q hq
      have hr : 0 < q.1 := hq.1
      have hα1 : -Real.pi < q.2 := hq.2.1
      have hα2 : q.2 < Real.pi := hq.2.2
      simp only [polarCoord_symm_apply, smul_eq_mul, Set.indicator_apply, S, mem_setOf_eq, mem_Icc]
      have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq q.2; nlinarith
      have hcos_sub : Real.cos θ * (q.1 * Real.cos q.2) + Real.sin θ * (q.1 * Real.sin q.2) =
          q.1 * Real.cos (q.2 - θ) := by
        rw [Real.cos_sub]; ring
      have hiff : (0 ≤ q.1 * Real.cos q.2 ∧ 0 ≤ Real.cos θ * (q.1 * Real.cos q.2) +
          Real.sin θ * (q.1 * Real.sin q.2)) ↔ θ - Real.pi / 2 ≤ q.2 ∧ q.2 ≤ Real.pi / 2 := by
        rw [hcos_sub, mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hr]
        constructor
        · rintro ⟨hc1, hc2⟩
          have h1' : -Real.pi / 2 ≤ q.2 ∧ q.2 ≤ Real.pi / 2 := by
            by_contra hcon; push Not at hcon
            rcases lt_or_ge q.2 (-Real.pi / 2) with hlt | hge
            · have : Real.cos q.2 < 0 := by
                rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
              linarith
            · have hgt : Real.pi / 2 < q.2 := hcon hge
              have : Real.cos q.2 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
              linarith
          have h2' : θ - Real.pi / 2 ≤ q.2 := by
            by_contra hlt; push Not at hlt
            have : Real.cos (q.2 - θ) < 0 := by
              rw [← Real.cos_neg]
              exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [h1'.1, hθlt])
            linarith
          exact ⟨h2', h1'.2⟩
        · rintro ⟨hlo, hhi⟩
          exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhi⟩,
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩
      by_cases hmem : θ - Real.pi / 2 ≤ q.2 ∧ q.2 ≤ Real.pi / 2
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hmem) h),
          ite_eq_left_iff.mpr (fun h => absurd hmem h), hsq]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hmem),
          ite_eq_right_iff.mpr (fun h => absurd h hmem), mul_zero, mul_zero]
    rw [polarCoord_target, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod_mul (f := fun r => r * Real.exp (-r ^ 2 / 2))
        (g := (Icc (θ - Real.pi / 2) (Real.pi / 2)).indicator (fun _ => (2 * Real.pi)⁻¹)),
      sr_int_x_exp_Ioi 0,
      setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Icc_subset_Ioo (by linarith [hθ0, Real.pi_pos]) (by linarith [Real.pi_pos])),
      setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
    ring

end GaussianHemisphere1

end Modular
end APSPResearch
