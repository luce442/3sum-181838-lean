/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactGauss2 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGauss1
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — 3D Hemisphere Width Formulas & Limits (ModSrContactGauss2)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace ENNReal

section GaussianHemisphere2

noncomputable def srE0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Positive-hemisphere Gaussian width integral `w₊(T)`. -/
noncomputable def srHalfWidthPos (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hT : T.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ u in {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0}, support T hT u ∂stdGaussian (EuclideanSpace ℝ (Fin 3))

/-- Negative-hemisphere Gaussian width integral `w₋(T)`. -/
noncomputable def srHalfWidthNeg (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hT : T.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ u in {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0}, support T hT u ∂stdGaussian (EuclideanSpace ℝ (Fin 3))

theorem sr_e0_norm : ‖srE0‖ = 1 := by simp [srE0]

theorem sr_inner_e0 (u : EuclideanSpace ℝ (Fin 3)) : ⟪u, srE0⟫ = u 0 := by
  simp [srE0, EuclideanSpace.inner_single_right]

theorem sr_measure_zero_coord0 :
    stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | u 0 = 0} = 0 := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (innerSL ℝ srE0) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [sr_e0_norm]
  have hpre : {u : EuclideanSpace ℝ (Fin 3) | u 0 = 0} = (innerSL ℝ srE0) ⁻¹' {0} := by
    ext u; simp [real_inner_comm, sr_inner_e0]
  rw [hpre, ← Measure.map_apply (innerSL ℝ srE0).continuous.measurable (measurableSet_singleton 0),
    hmap, gaussianReal_apply_eq_integral _ one_ne_zero,
    Measure.restrict_singleton, measure_singleton, zero_smul, integral_zero_measure,
    ENNReal.ofReal_zero]

theorem sr_meas_coord0 : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => u 0) :=
  (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable

/-- `w₊(T) + w₋(T) = (dist p₁ p₂ + dist p₀ p₂ + dist p₀ p₁) / 2`. -/
theorem sr_halfWidth_add (p0 p1 p2 : EuclideanSpace ℝ (Fin 3)) :
    srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {p0, p1, p2} (Finset.insert_nonempty _ _) =
      (dist p1 p2 + dist p0 p2 + dist p0 p1) / 2 := by
  set T : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  let P : Set (EuclideanSpace ℝ (Fin 3)) := {u | 0 < u 0}
  let N : Set (EuclideanSpace ℝ (Fin 3)) := {u | u 0 < 0}
  have hneg : MeasurableSet N := measurableSet_lt sr_meas_coord0 measurable_const
  have hdisj : Disjoint P N := Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [hu1.out, hu2.out]
  have hunion : ((P ∪ N : Set (EuclideanSpace ℝ (Fin 3))) : Set _) =ᵐ[stdGaussian _] univ := by
    rw [ae_eq_univ, Set.compl_union]
    have hsub : Pᶜ ∩ Nᶜ ⊆ {u | u 0 = 0} := by
      rintro u ⟨h1, h2⟩; simp only [P, N, mem_compl_iff, mem_ofPred_eq, not_lt] at h1 h2
      show u 0 = 0; linarith
    exact measure_mono_null hsub sr_measure_zero_coord0
  have hint := integrable_support T hT
  unfold srHalfWidthPos srHalfWidthNeg
  rw [← mul_add, ← setIntegral_union hdisj hneg hint.integrableOn hint.integrableOn,
    setIntegral_congr_set hunion, setIntegral_univ]
  have hm := meanWidth_triangle p0 p1 p2
  unfold meanWidth at hm
  linarith [dist_comm p0 p1, dist_comm p1 p2, dist_comm p2 p0]

/-- Limit `meanWidth (insert (-M • e₀) T) - M → w₊(T)` as `M → ∞` (when `0 ∈ T`). -/
theorem sr_tendsto_halfWidthPos {T : Finset (EuclideanSpace ℝ (Fin 3))} (h0 : 0 ∈ T) :
    Tendsto (fun M : ℝ =>
      meanWidth (insert (-(M • srE0)) T) (Finset.insert_nonempty _ _) - M) atTop
      (𝓝 (srHalfWidthPos T ⟨0, h0⟩)) := by
  have hT : T.Nonempty := ⟨0, h0⟩
  have hpos : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0} :=
    measurableSet_lt measurable_const sr_meas_coord0
  have heq : ∀ M : ℝ, 0 ≤ M →
      meanWidth (insert (-(M • srE0)) T) (Finset.insert_nonempty _ _) - M =
        Real.sqrt (2 * Real.pi) *
          ∫ u, (max (-M * u 0) (support T hT u) - max 0 (-M * u 0)) ∂stdGaussian _ := by
    intro M hM
    have hM_eq : M = meanWidth {0, -(M • srE0)} (Finset.insert_nonempty _ _) := by
      rw [meanWidth_pair, dist_zero_left, norm_neg, norm_smul, sr_e0_norm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hM]
    conv_lhs => arg 2; rw [hM_eq]
    unfold meanWidth
    rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [show support (insert (-(M • srE0)) T) (Finset.insert_nonempty _ _) u =
        max ⟪u, -(M • srE0)⟫ (support T hT u) by convert support_insert T hT (-(M • srE0)) u]
    simp only [support, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton, inner_zero_right, inner_neg_right, real_inner_smul_right, sr_inner_e0]
    ring_nf
  unfold srHalfWidthPos
  rw [← integral_indicator hpos]
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (support T hT)
      (F := fun M u => max (-M * u 0) (support T hT u) - max 0 (-M * u 0)) ?_ ?_
      (integrable_support T hT) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM; exact (heq M hM).symm
  · exact .of_forall fun M =>
      ((((IsGaussian.integrable_fun_id (μ := stdGaussian _)).inner_const (-(M • srE0)) |>.sup
          (integrable_support T hT)).sub ((integrable_const (0 : ℝ)).sup
          ((IsGaussian.integrable_fun_id (μ := stdGaussian _)).inner_const (-(M • srE0))))).aestronglyMeasurable.congr
          (ae_of_all _ fun u => by simp [inner_neg_right, real_inner_smul_right, sr_inner_e0]))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    refine ae_of_all _ fun u => ?_
    have hs := support_nonneg_of_zero_mem h0 u
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      (max_le (hs.trans (le_max_right _ _)) (le_max_left _ _)))]
    rcases le_total 0 (-M * u 0) with h | h
    · rw [max_eq_right h]; exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    · rw [max_eq_left h, max_eq_right (h.trans hs)]; linarith
  · have hae : ∀ᵐ u ∂stdGaussian (EuclideanSpace ℝ (Fin 3)), u 0 ≠ 0 := by
      rw [ae_iff]; simpa using sr_measure_zero_coord0
    filter_upwards [hae] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [Set.indicator_of_notMem (show u ∉ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} by
        simp [not_lt.mpr hlt.le])]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max 0 (support T hT u / (-u 0)))] with M hM
      have hM0 : 0 ≤ M := (le_max_left _ _).trans hM
      have hMu : support T hT u ≤ -M * u 0 := by
        have h1 := (le_max_right _ _).trans hM
        have h2 := (div_le_iff₀ (show 0 < -u 0 by linarith)).mp h1
        linarith
      rw [max_eq_left hMu, max_eq_right (by nlinarith), sub_self]
    · rw [Set.indicator_of_mem (show u ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} from hgt)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      have hMu : -M * u 0 ≤ 0 := by nlinarith
      rw [max_eq_right (hMu.trans (support_nonneg_of_zero_mem h0 u)), max_eq_left hMu, sub_zero]

/-- Limit `meanWidth (insert (M • e₀) T) - M → w₋(T)` as `M → ∞` (when `0 ∈ T`). -/
theorem sr_tendsto_halfWidthNeg {T : Finset (EuclideanSpace ℝ (Fin 3))} (h0 : 0 ∈ T) :
    Tendsto (fun M : ℝ =>
      meanWidth (insert (M • srE0) T) (Finset.insert_nonempty _ _) - M) atTop
      (𝓝 (srHalfWidthNeg T ⟨0, h0⟩)) := by
  let negIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearIsometryEquiv.neg ℝ
  have h0' : 0 ∈ T.image negIso := Finset.mem_image.mpr ⟨0, h0, map_zero _⟩
  have hlim := sr_tendsto_halfWidthPos h0'
  have heq : ∀ M : ℝ,
      meanWidth (insert (-(M • srE0)) (T.image negIso)) (Finset.insert_nonempty _ _) =
        meanWidth (insert (M • srE0) T) (Finset.insert_nonempty _ _) := fun M => by
    have h1 := meanWidth_linearIsometry negIso.toLinearIsometry (insert (M • srE0) T)
      (Finset.insert_nonempty _ _)
    simpa [negIso, Finset.image_insert] using h1
  have hW : srHalfWidthPos (T.image negIso) ⟨0, h0'⟩ = srHalfWidthNeg T ⟨0, h0⟩ := by
    unfold srHalfWidthPos srHalfWidthNeg
    congr 1
    have hmp : MeasurePreserving negIso (stdGaussian _) (stdGaussian _) :=
      ⟨negIso.continuous.measurable, stdGaussian_map negIso⟩
    have hpos : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0} :=
      measurableSet_lt measurable_const sr_meas_coord0
    have hneg : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0} :=
      measurableSet_lt sr_meas_coord0 measurable_const
    rw [← integral_indicator hpos, ← integral_indicator hneg,
      ← hmp.integral_comp negIso.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hmem : negIso u ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} ↔ u 0 < 0 := by
      simp [negIso]
    by_cases hu : u ∈ {v : EuclideanSpace ℝ (Fin 3) | v 0 < 0}
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
      have hne : (Finset.image (⇑negIso) T).Nonempty := Finset.Nonempty.image ⟨0, h0⟩ _
      have h1 : support (Finset.image (⇑negIso) T) ⟨0, h0'⟩ (negIso u) =
          (Finset.image (⇑negIso) T).sup' hne (fun x => ⟪negIso u, x⟫) := rfl
      rw [h1, Finset.sup'_image]; simp [support, negIso]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  rw [← hW]
  exact hlim.congr fun M => by rw [heq M]

/-- Coordinate split of `stdGaussian ℝ³` into `(u 0, (u 1, u 2))`. -/
theorem sr_stdGaussian_split3 :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun u => (u 0, (u 1, u 2))) =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × (ℝ × ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3)).prod
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))
  change (stdGaussian (EuclideanSpace ℝ (Fin 3))).map L = _
  apply Measure.ext_of_charFunDual
  ext f
  set a := f (1, (0, 0)); set b := f (0, (1, 0)); set c := f (0, (0, 1))
  have hf_eq : ∀ p : ℝ × (ℝ × ℝ), f p = a * p.1 + b * p.2.1 + c * p.2.2 := fun p => by
    have : p = p.1 • (1, (0, 0)) + p.2.1 • (0, (1, 0)) + p.2.2 • (0, (0, 1)) := by
      ext <;> simp
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]; simp [a, b, c, mul_comm]
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
  have hfL : ∀ u : EuclideanSpace ℝ (Fin 3), f (L u) = ⟪u, v⟫ := fun u => by
    rw [hf_eq (L u), EuclideanSpace.inner_eq_star_dotProduct]
    simp [L, v, Fin.sum_univ_three, dotProduct, mul_comm]
  rw [charFunDual_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [hfL]
  have hcf : ∫ x, Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I) ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin 3))) v := by rw [charFun_apply]
  rw [hcf, charFun_stdGaussian]
  have hnorm : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_three]
  rw [show ((‖v‖ : ℂ) ^ 2) = ((‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, hnorm, charFunDual_apply]
  have h1d : ∀ r : ℝ, ∫ x : ℝ, Complex.exp ((r * x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(r ^ 2 / 2)) := fun r => by
    have h := charFun_gaussianReal (μ := 0) (v := 1) r
    rw [charFun_apply_real] at h; simpa [mul_comm] using h
  have hprod : ∫ p : ℝ × (ℝ × ℝ), Complex.exp ((f p : ℂ) * Complex.I)
      ∂(gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∫ x : ℝ, Complex.exp ((a * x : ℂ) * Complex.I) ∂gaussianReal 0 1) *
        ((∫ y : ℝ, Complex.exp ((b * y : ℂ) * Complex.I) ∂gaussianReal 0 1) *
         (∫ z : ℝ, Complex.exp ((c * z : ℂ) * Complex.I) ∂gaussianReal 0 1)) := by
    rw [← integral_prod_mul, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [hf_eq p, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
  rw [hprod, h1d a, h1d b, h1d c, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

set_option maxHeartbeats 2400000 in
/-- **3D hemisphere width difference formula**: for a triangle `{p₀, p₁, p₂} ⊆ ℝ³` with
first coordinates `(-z/2, 0, z/2)` (`z > 0`),
`w₊(T) - w₋(T) = srPhi (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) z / 2`. -/
theorem sr_halfWidth_sub (p0 p1 p2 : EuclideanSpace ℝ (Fin 3)) {z : ℝ} (hz : 0 < z)
    (hx0 : p0 0 = -z / 2) (hx1 : p1 0 = 0) (hx2 : p2 0 = z / 2) :
    srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) -
      srHalfWidthNeg {p0, p1, p2} (Finset.insert_nonempty _ _) =
      srPhi (dist p1 p2) (dist p0 p2) (dist p0 p1) z / 2 := by
  set T : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  set γ1 := gaussianReal 0 1
  set γ2 := γ1.prod γ1
  let split : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ) := fun u => (u 0, (u 1, u 2))
  have hsplit_meas : Measurable split :=
    sr_meas_coord0.prodMk (((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable).prodMk
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable))
  have hmp : MeasurePreserving split (stdGaussian _) (γ1.prod γ2) :=
    ⟨hsplit_meas, sr_stdGaussian_split3⟩
  let aF : ℝ × ℝ → ℝ := fun q => q.1 * (p0 1 - p1 1) + q.2 * (p0 2 - p1 2)
  let bF : ℝ × ℝ → ℝ := fun q => q.1 * (p2 1 - p1 1) + q.2 * (p2 2 - p1 2)
  let cF : ℝ × ℝ → ℝ := fun q => q.1 * p1 1 + q.2 * p1 2
  let fF : ℝ → ℝ × ℝ → ℝ := fun x q =>
    cF q + max (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q))
  have hsup : ∀ u : EuclideanSpace ℝ (Fin 3), support T hT u = fF (u 0) (u 1, u 2) := by
    intro u
    simp only [support, T, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      star_trivial, hx0, hx1, hx2, fF, aF, bF, cF]
    have e0 : -z / 2 * u 0 + p0 1 * u 1 + p0 2 * u 2 =
        (u 1 * p1 1 + u 2 * p1 2) + (-(z / 2) * u 0 + (u 1 * (p0 1 - p1 1) + u 2 * (p0 2 - p1 2))) := by ring
    have e1 : 0 * u 0 + p1 1 * u 1 + p1 2 * u 2 = (u 1 * p1 1 + u 2 * p1 2) + 0 := by ring
    have e2 : z / 2 * u 0 + p2 1 * u 1 + p2 2 * u 2 =
        (u 1 * p1 1 + u 2 * p1 2) + ((z / 2) * u 0 + (u 1 * (p2 1 - p1 1) + u 2 * (p2 2 - p1 2))) := by ring
    rw [e0, e1, e2, ← add_max, ← add_max]
  -- Rewrite `w₊ - w₋` as `√(2π) ∫ q ∂γ2, ∫ x in Ioi 0, (fF x q - fF (-x) q) ∂γ1`.
  have hdiff_eq : srHalfWidthPos T hT - srHalfWidthNeg T hT =
      Real.sqrt (2 * Real.pi) *
        ∫ q : ℝ × ℝ, (∫ x in Ioi (0 : ℝ), (fF x q - fF (-x) q) ∂γ1) ∂γ2 := by
    have hf_int : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) (γ1.prod γ2) := by
      rw [← sr_stdGaussian_split3]
      exact (integrable_map_measure (by unfold fF aF bF cF; fun_prop) hsplit_meas.aemeasurable).mpr
        ((integrable_support T hT).congr (ae_of_all _ fun u => hsup u))
    have hneg_map : γ1.map Neg.neg = γ1 := by
      have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
      simpa using h
    have hpos_eq : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0}, support T hT u ∂stdGaussian _ =
        ∫ q : ℝ × ℝ, (∫ x in Ioi (0 : ℝ), fF x q ∂γ1) ∂γ2 := by
      have h1 : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0}, support T hT u ∂stdGaussian _ =
          ∫ p in Ioi (0 : ℝ) ×ˢ univ, fF p.1 p.2 ∂(γ1.prod γ2) := by
        have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) := by unfold fF aF bF cF; fun_prop
        rw [← sr_stdGaussian_split3, ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
          integral_map hsplit_meas.aemeasurable (hm.indicator (measurableSet_Ioi.prod MeasurableSet.univ)).aestronglyMeasurable,
          ← integral_indicator (measurableSet_lt measurable_const sr_meas_coord0)]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        by_cases hu : 0 < u 0
        · rw [Set.indicator_of_mem (show u ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} from hu),
            Set.indicator_of_mem (show split u ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hu, trivial⟩), hsup]
        · rw [Set.indicator_of_notMem (show u ∉ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} from hu),
            Set.indicator_of_notMem (show split u ∉ Ioi (0 : ℝ) ×ˢ univ from fun h => hu h.1)]
      have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2)
          ((γ1.restrict (Ioi (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_int.integrableOn
      rw [h1, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hprod_int]
    have hneg_eq : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0}, support T hT u ∂stdGaussian _ =
        ∫ q : ℝ × ℝ, (∫ x in Ioi (0 : ℝ), fF (-x) q ∂γ1) ∂γ2 := by
      have h1 : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0}, support T hT u ∂stdGaussian _ =
          ∫ p in Iio (0 : ℝ) ×ˢ univ, fF p.1 p.2 ∂(γ1.prod γ2) := by
        have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) := by unfold fF aF bF cF; fun_prop
        rw [← sr_stdGaussian_split3, ← integral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
          integral_map hsplit_meas.aemeasurable (hm.indicator (measurableSet_Iio.prod MeasurableSet.univ)).aestronglyMeasurable,
          ← integral_indicator (measurableSet_lt sr_meas_coord0 measurable_const)]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        by_cases hu : u 0 < 0
        · rw [Set.indicator_of_mem (show u ∈ {v : EuclideanSpace ℝ (Fin 3) | v 0 < 0} from hu),
            Set.indicator_of_mem (show split u ∈ Iio (0 : ℝ) ×ˢ univ from ⟨hu, trivial⟩), hsup]
        · rw [Set.indicator_of_notMem (show u ∉ {v : EuclideanSpace ℝ (Fin 3) | v 0 < 0} from hu),
            Set.indicator_of_notMem (show split u ∉ Iio (0 : ℝ) ×ˢ univ from fun h => hu h.1)]
      have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2)
          ((γ1.restrict (Iio (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_int.integrableOn
      rw [h1, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      change ∫ x in Iio (0 : ℝ), fF x q ∂γ1 = ∫ x in Ioi (0 : ℝ), fF (-x) q ∂γ1
      have hm_q : Measurable (fun x : ℝ => fF x q) := by unfold fF; fun_prop
      conv_lhs => rw [← hneg_map]
      rw [← integral_indicator measurableSet_Iio,
        integral_map measurable_neg.aemeasurable (hm_q.indicator measurableSet_Iio).aestronglyMeasurable,
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (show -x ∈ Iio (0 : ℝ) from neg_lt_zero.mpr hx),
          Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      · rw [Set.indicator_of_notMem (show -x ∉ Iio (0 : ℝ) by simp; linarith),
          Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    unfold srHalfWidthPos srHalfWidthNeg
    rw [← mul_sub, hpos_eq, hneg_eq, ← integral_sub]
    · congr 1; refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have hbd : ∀ x : ℝ, |fF x q| ≤ (z / 2) * |x| + (|cF q| + |aF q| + |bF q|) := fun x => by
        simp only [fF]
        have h1 : |max (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q))| ≤
            (z / 2) * |x| + |aF q| + |bF q| := by
          rw [abs_le]; constructor
          · nlinarith [le_max_left (0 : ℝ) ((z / 2) * x + bF q),
              le_max_right (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q)),
              abs_nonneg x, abs_nonneg (aF q), abs_nonneg (bF q), hz]
          · exact max_le (by nlinarith [neg_abs_le x, le_abs_self x, le_abs_self (aF q), abs_nonneg (bF q)])
              (max_le (by positivity) (by nlinarith [neg_abs_le x, le_abs_self x, le_abs_self (bF q), abs_nonneg (aF q)]))
        linarith [abs_add_le (cF q) (max (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q)))]
      have hlin : Integrable (fun x : ℝ => |x|) γ1 := (IsGaussian.integrable_fun_id (μ := γ1)).abs
      have hfq : IntegrableOn (fun x => fF x q) (Ioi 0) γ1 :=
        ((hlin.const_mul (z / 2)).add (integrable_const (|cF q| + |aF q| + |bF q|))).integrableOn.mono'
          (by unfold fF; fun_prop) (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbd x)
      have hfq' : IntegrableOn (fun x => fF (-x) q) (Ioi 0) γ1 :=
        ((hlin.const_mul (z / 2)).add (integrable_const (|cF q| + |aF q| + |bF q|))).integrableOn.mono'
          (by unfold fF; fun_prop) (ae_of_all _ fun x => by
            simpa only [Real.norm_eq_abs, Pi.add_apply, abs_neg] using hbd (-x))
      exact (integral_sub hfq hfq').symm
    · have hp : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) ((γ1.restrict (Ioi (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_int.integrableOn
      exact hp.integral_prod_right
    · have hf_neg : Integrable (fun p : ℝ × (ℝ × ℝ) => fF (-p.1) p.2) (γ1.prod γ2) := by
        have hmp' : MeasurePreserving (Prod.map Neg.neg id) (γ1.prod γ2) (γ1.prod γ2) :=
          ⟨measurable_neg.prodMap measurable_id, by
            rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, hneg_map, Measure.map_id]⟩
        exact hmp'.integrable_comp_of_integrable hf_int
      have hp : Integrable (fun p : ℝ × (ℝ × ℝ) => fF (-p.1) p.2) ((γ1.restrict (Ioi (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_neg.integrableOn
      exact hp.integral_prod_right
  -- For each fixed `q = (u₁, u₂)`, apply `sr_gauss_1d_max_diff`.
  let K : ℝ → ℝ × ℝ → ℝ := fun t q =>
    (γ1 {x | 0 ≤ Real.sqrt (1 - t ^ 2) * (z / 2) * x + bF q ∧
             0 ≤ Real.sqrt (1 - t ^ 2) * z * x + (bF q - aF q)}).toReal -
    (γ1 {x | 0 ≤ Real.sqrt (1 - t ^ 2) * (-z / 2) * x + aF q ∧
             0 ≤ Real.sqrt (1 - t ^ 2) * (-z) * x + (aF q - bF q)}).toReal
  have h1d_q : ∀ q : ℝ × ℝ,
      Real.sqrt (2 * Real.pi) * ∫ x in Ioi (0 : ℝ), (fF x q - fF (-x) q) ∂γ1 =
        z * ∫ t in (0 : ℝ)..1, K t q := by
    intro q
    set a := aF q; set b := bF q
    have hK_Ioi : ∀ (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        (a + b ≤ 0 →
          K t q = (γ1 (Ioi ((-2 * b / z) / Real.sqrt (1 - t ^ 2)))).toReal -
                  (γ1 (Ioi ((-2 * a / z) / Real.sqrt (1 - t ^ 2)))).toReal) ∧
        (0 < a + b →
          K t q = 2 * (γ1 (Ioi (((a - b) / z) / Real.sqrt (1 - t ^ 2)))).toReal - 1) := by
      intro t ht
      have hst : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      have hIoi_eq : ∀ r : ℝ, (γ1 (Ici r)).toReal = (γ1 (Ioi r)).toReal := fun r => by
        rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianReal_apply_eq_integral _ one_ne_zero,
          setIntegral_congr_set Ioi_ae_eq_Ici]
      have hIic_eq : ∀ r : ℝ, (γ1 (Iic r)).toReal = 1 - (γ1 (Ioi r)).toReal := fun r => by
        have htot : (γ1 univ).toReal = 1 := by simp [γ1]
        have hsp : γ1 (Iic r) + γ1 (Ioi r) = γ1 univ := by
          rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.out, h2.out])
            measurableSet_Ioi, Iic_union_Ioi]
        have := congrArg ENNReal.toReal hsp
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), htot] at this
        linarith
      have hsym_Iic : ∀ r : ℝ, (γ1 (Iic (-r))).toReal = (γ1 (Ioi r)).toReal := fun r => by
        rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianReal_apply_eq_integral _ one_ne_zero]
        congr 1; congr 1
        have h := integral_comp_neg_Ioi (c := r) (f := gaussianPDFReal 0 1)
        rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [gaussianPDFReal, sub_zero, neg_sq]
      constructor
      · intro hab
        have s1 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (z / 2) * x + b ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * z * x + (b - a)} = Ici ((-2 * b / z) / Real.sqrt (1 - t ^ 2)) := by
          ext x; simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hst]
          constructor
          · rintro ⟨h1, _⟩; rw [div_le_iff₀ hz]; linarith
          · intro h1; rw [div_le_iff₀ hz] at h1; exact ⟨by linarith, by linarith⟩
        have s2 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (-z / 2) * x + a ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * (-z) * x + (a - b)} = Iic (-((-2 * a / z) / Real.sqrt (1 - t ^ 2))) := by
          ext x; simp only [mem_ofPred_eq, mem_Iic, ← neg_div, le_div_iff₀ hst]
          constructor
          · rintro ⟨h1, _⟩; rw [le_div_iff₀ hz]; linarith
          · intro h1; rw [le_div_iff₀ hz] at h1; exact ⟨by linarith, by linarith⟩
        simp only [K, a, b, s1, s2, hIoi_eq, hsym_Iic]
      · intro hab
        have s1 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (z / 2) * x + b ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * z * x + (b - a)} = Ici (((a - b) / z) / Real.sqrt (1 - t ^ 2)) := by
          ext x; simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hst]
          constructor
          · rintro ⟨_, h2⟩; rw [div_le_iff₀ hz]; linarith
          · intro h2; rw [div_le_iff₀ hz] at h2; exact ⟨by linarith, by linarith⟩
        have s2 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (-z / 2) * x + a ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * (-z) * x + (a - b)} = Iic (((a - b) / z) / Real.sqrt (1 - t ^ 2)) := by
          ext x; simp only [mem_ofPred_eq, mem_Iic, le_div_iff₀ hst]
          constructor
          · rintro ⟨_, h2⟩; rw [le_div_iff₀ hz]; linarith
          · intro h2; rw [le_div_iff₀ hz] at h2; exact ⟨by linarith, by linarith⟩
        simp only [K, a, b, s1, s2, hIoi_eq, hIic_eq]; ring
    have hae_Ioo : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    rcases le_or_gt (a + b) 0 with hab | hab
    · have hfx : ∀ x : ℝ, fF x q - fF (-x) q =
          (z / 2) * (max (x - (-2 * b / z)) 0 - max (-x - (-2 * b / z)) 0) -
          (z / 2) * (max (x - (-2 * a / z)) 0 - max (-x - (-2 * a / z)) 0) := fun x => by
        have hf1 : ∀ y : ℝ, max (-(z / 2) * y + a) (max 0 ((z / 2) * y + b)) =
            (z / 2) * max (-y - (-2 * a / z)) 0 + (z / 2) * max (y - (-2 * b / z)) 0 := fun y => by
          have e1 : -(z / 2) * y + a = (z / 2) * (-y - (-2 * a / z)) := by field_simp [hz.ne']; ring
          have e2 : (z / 2) * y + b = (z / 2) * (y - (-2 * b / z)) := by field_simp [hz.ne']; ring
          rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ z / 2),
            mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ z / 2), mul_zero, ← e1, ← e2]
          rcases le_total (-(z / 2) * y + a) 0 with h1 | h1 <;>
            rcases le_total ((z / 2) * y + b) 0 with h2 | h2
          · rw [max_eq_right h1, max_eq_right h2, max_eq_left h2, max_eq_right h1, add_zero]
          · rw [max_eq_right h1, max_eq_left h2, max_eq_right h2, max_eq_right (h1.trans h2), zero_add]
          · rw [max_eq_left h1, max_eq_right h2, max_eq_left h2, max_eq_left h1, add_zero]
          · have hz1 : -(z / 2) * y + a = 0 := by linarith
            have hz2 : (z / 2) * y + b = 0 := by linarith
            simp [hz1, hz2]
        simp only [fF, a, b, hf1]; ring
      have hint_m : ∀ r : ℝ, IntegrableOn (fun x : ℝ => max (x - r) 0 - max (-x - r) 0) (Ioi 0) γ1 := fun r => by
        have hlin : Integrable (fun x : ℝ => |x|) γ1 := (IsGaussian.integrable_fun_id (μ := γ1)).abs
        refine ((hlin.const_mul 2).add (integrable_const (2 * |r|))).integrableOn.mono'
          (by fun_prop) (ae_of_all _ fun x => ?_)
        simp only [Real.norm_eq_abs, Pi.add_apply]
        have b1 : max (x - r) 0 ≤ |x| + |r| := max_le (by linarith [le_abs_self x, neg_abs_le r]) (by positivity)
        have b2 : max (-x - r) 0 ≤ |x| + |r| := max_le (by linarith [neg_abs_le x, neg_abs_le r]) (by positivity)
        rw [abs_le]; constructor <;> linarith [le_max_right (x - r) 0, le_max_right (-x - r) 0]
      have hint_I : ∀ r : ℝ, IntervalIntegrable
          (fun t : ℝ => (γ1 (Ioi (r / Real.sqrt (1 - t ^ 2)))).toReal) volume 0 1 := fun r => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
        · have hanti : Antitone (fun u : ℝ => (γ1 (Ioi u)).toReal) :=
            fun u1 u2 hu => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hu))
          exact (hanti.measurable.comp (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hfx x),
        integral_sub ((hint_m _).const_mul _) ((hint_m _).const_mul _),
        integral_const_mul, integral_const_mul,
        intervalIntegral.integral_congr_ae (hae_Ioo.mono fun t ht hmem => (hK_Ioi t (ht hmem)).1 hab),
        intervalIntegral.integral_sub (hint_I _) (hint_I _)]
      have h1 := sr_gauss_1d_max_diff (-2 * b / z)
      have h2 := sr_gauss_1d_max_diff (-2 * a / z)
      change √(2 * Real.pi) * (z / 2 * ∫ x in Ioi 0, (max (x - -2 * b / z) 0 - max (-x - -2 * b / z) 0) ∂gaussianReal 0 1 -
          z / 2 * ∫ x in Ioi 0, (max (x - -2 * a / z) 0 - max (-x - -2 * a / z) 0) ∂gaussianReal 0 1) =
        z * ((∫ t in (0 : ℝ)..1, ((gaussianReal 0 1) (Ioi (-2 * b / z / √(1 - t ^ 2)))).toReal) -
          ∫ t in (0 : ℝ)..1, ((gaussianReal 0 1) (Ioi (-2 * a / z / √(1 - t ^ 2)))).toReal)
      linear_combination (z / 2) * h1 - (z / 2) * h2
    · have hfx : ∀ x : ℝ, fF x q - fF (-x) q =
          -z * x + z * (max (x - (a - b) / z) 0 - max (-x - (a - b) / z) 0) := fun x => by
        have hf1 : ∀ y : ℝ, max (-(z / 2) * y + a) (max 0 ((z / 2) * y + b)) =
            (-(z / 2) * y + a) + z * max (y - (a - b) / z) 0 := fun y => by
          have e1 : z * (y - (a - b) / z) = ((z / 2) * y + b) - (-(z / 2) * y + a) := by
            field_simp [hz.ne']; ring
          rw [mul_max_of_nonneg _ _ hz.le, mul_zero, e1]
          rcases le_total (-(z / 2) * y + a) ((z / 2) * y + b) with h1 | h1
          · have h2 : 0 ≤ (z / 2) * y + b := by linarith
            rw [max_eq_right h2, max_eq_right h1, max_eq_left (by linarith)]; ring
          · have h2 : 0 ≤ -(z / 2) * y + a := by linarith
            rw [max_eq_left (max_le h2 h1), max_eq_right (by linarith)]; ring
        simp only [fF, a, b, hf1]; ring
      have hint_x : IntegrableOn (fun x : ℝ => -z * x) (Ioi 0) γ1 :=
        ((IsGaussian.integrable_fun_id (μ := γ1)).const_mul (-z)).integrableOn
      have hint_m : IntegrableOn (fun x : ℝ => z * (max (x - (a - b) / z) 0 - max (-x - (a - b) / z) 0))
          (Ioi 0) γ1 := by
        have hlin : Integrable (fun x : ℝ => |x|) γ1 := (IsGaussian.integrable_fun_id (μ := γ1)).abs
        refine (((hlin.const_mul 2).add (integrable_const (2 * |(a - b) / z|))).const_mul z).integrableOn.mono'
          (by fun_prop) (ae_of_all _ fun x => ?_)
        simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul, abs_of_pos hz]
        apply mul_le_mul_of_nonneg_left _ hz.le
        have b1 : max (x - (a - b) / z) 0 ≤ |x| + |(a - b) / z| :=
          max_le (by linarith [le_abs_self x, neg_abs_le ((a - b) / z)]) (by positivity)
        have b2 : max (-x - (a - b) / z) 0 ≤ |x| + |(a - b) / z| :=
          max_le (by linarith [neg_abs_le x, neg_abs_le ((a - b) / z)]) (by positivity)
        rw [abs_le]; constructor <;> linarith [le_max_right (x - (a - b) / z) 0, le_max_right (-x - (a - b) / z) 0]
      have hix : Real.sqrt (2 * Real.pi) * ∫ x in Ioi (0 : ℝ), x ∂γ1 = 1 := by
        rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero,
          ← integral_const_mul]
        have h1 : ∫ x : ℝ, Real.sqrt (2 * Real.pi) * (gaussianPDFReal 0 1 x • (Ioi (0 : ℝ)).indicator (fun y => y) x) =
            ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun y => y * Real.exp (-y ^ 2 / 2)) x := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Ioi (0 : ℝ)
          · simp only [Set.indicator_of_mem hx, smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
            have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hpi]
          · simp [Set.indicator_of_notMem hx]
        rw [h1, integral_indicator measurableSet_Ioi, sr_int_x_exp_Ioi 0]; norm_num
      have hint_I : IntervalIntegrable
          (fun t : ℝ => (γ1 (Ioi (((a - b) / z) / Real.sqrt (1 - t ^ 2)))).toReal) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
        · have hanti : Antitone (fun u : ℝ => (γ1 (Ioi u)).toReal) :=
            fun u1 u2 hu => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hu))
          exact (hanti.measurable.comp (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hfx x),
        integral_add hint_x hint_m, integral_const_mul, integral_const_mul,
        intervalIntegral.integral_congr_ae (hae_Ioo.mono fun t ht hmem => (hK_Ioi t (ht hmem)).2 hab),
        intervalIntegral.integral_sub (hint_I.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      have h1 := sr_gauss_1d_max_diff ((a - b) / z)
      simp only [sub_zero, smul_eq_mul, one_mul]
      change √(2 * Real.pi) * (-z * ∫ x in Ioi 0, x ∂gaussianReal 0 1 +
          z * ∫ x in Ioi 0, (max (x - (a - b) / z) 0 - max (-x - (a - b) / z) 0) ∂gaussianReal 0 1) =
        z * (2 * (∫ t in (0 : ℝ)..1, ((gaussianReal 0 1) (Ioi ((a - b) / z / √(1 - t ^ 2)))).toReal) - 1)
      linear_combination (-z) * hix + z * h1
  -- Swap `∫ q ∂γ2` and `∫ t in 0..1` by Fubini, then apply `sr_gaussian_orthant_prob`.
  rw [hdiff_eq, ← integral_const_mul]
  simp_rw [h1d_q]
  rw [integral_const_mul]
  have hFub : ∫ q : ℝ × ℝ, (∫ t in (0 : ℝ)..1, K t q) ∂γ2 =
      ∫ t in (0 : ℝ)..1, (∫ q : ℝ × ℝ, K t q ∂γ2) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hK_meas : Measurable (Function.uncurry K) := by
      let S1 : Set ((ℝ × (ℝ × ℝ)) × ℝ) :=
        {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (z / 2) * w.2 + bF w.1.2 ∧
             0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * z * w.2 + (bF w.1.2 - aF w.1.2)}
      let S2 : Set ((ℝ × (ℝ × ℝ)) × ℝ) :=
        {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z / 2) * w.2 + aF w.1.2 ∧
             0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z) * w.2 + (aF w.1.2 - bF w.1.2)}
      have hS1 : MeasurableSet S1 := by
        change MeasurableSet ({w : (ℝ × (ℝ × ℝ)) × ℝ | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (z / 2) * w.2 + bF w.1.2} ∩
          {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * z * w.2 + (bF w.1.2 - aF w.1.2)})
        exact (measurableSet_le measurable_const (by unfold bF; fun_prop)).inter
          (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
      have hS2 : MeasurableSet S2 := by
        change MeasurableSet ({w : (ℝ × (ℝ × ℝ)) × ℝ | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z / 2) * w.2 + aF w.1.2} ∩
          {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z) * w.2 + (aF w.1.2 - bF w.1.2)})
        exact (measurableSet_le measurable_const (by unfold aF; fun_prop)).inter
          (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
      have hm1 : Measurable (fun p : ℝ × (ℝ × ℝ) => (γ1 (Prod.mk p ⁻¹' S1)).toReal) :=
        (measurable_measure_prodMk_left hS1).ennreal_toReal
      have hm2 : Measurable (fun p : ℝ × (ℝ × ℝ) => (γ1 (Prod.mk p ⁻¹' S2)).toReal) :=
        (measurable_measure_prodMk_left hS2).ennreal_toReal
      exact hm1.sub hm2
    have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Ioc (0 : ℝ) 1)).prod γ2) := by
      refine (integrable_const (2 : ℝ)).mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, K, Real.norm_eq_abs]
      have b1 : (γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (z / 2) * x + bF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * z * x + (bF p.2 - aF p.2)}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      have b2 : (γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z / 2) * x + aF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z) * x + (aF p.2 - bF p.2)}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (z / 2) * x + bF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * z * x + (bF p.2 - aF p.2)}),
        ENNReal.toReal_nonneg (a := γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z / 2) * x + aF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z) * x + (aF p.2 - bF p.2)})]
    exact (integral_integral_swap hK_int).symm
  rw [hFub]
  -- Evaluate `∫ q, K t q ∂γ2` for `t ∈ (0, 1)` via `sr_gaussian_orthant_prob`.
  have hK_eval : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ q : ℝ × ℝ, K t q ∂γ2 =
        (srAngle (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) -
         srAngle (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2))) / (2 * Real.pi) := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    set s := Real.sqrt (1 - t ^ 2)
    have hs0 : 0 < s := Real.sqrt_pos.mpr h1t
    have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    let pt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun p => WithLp.toLp 2 ![s * p 0, p 1, p 2]
    set v21 := pt p2 - pt p1; set v20 := pt p2 - pt p0
    set v01 := pt p0 - pt p1; set v02 := pt p0 - pt p2
    have hnorm_v21 : ‖v21‖ = Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) := by
      have hd : dist p1 p2 ^ 2 = (z / 2) ^ 2 + (p2 1 - p1 1) ^ 2 + (p2 2 - p1 2) ^ 2 := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hx1, hx2]
      have hn : ‖v21‖ ^ 2 = dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v21, pt, Fin.sum_univ_three, hx1, hx2]
        rw [hd]; linear_combination (z ^ 2 / 4) * hs2
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_v01 : ‖v01‖ = Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) := by
      have hd : dist p0 p1 ^ 2 = (z / 2) ^ 2 + (p0 1 - p1 1) ^ 2 + (p0 2 - p1 2) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hx0, hx1]; ring
      have hn : ‖v01‖ ^ 2 = dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v01, pt, Fin.sum_univ_three, hx0, hx1]
        rw [hd]; linear_combination (z ^ 2 / 4) * hs2
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_v20 : ‖v20‖ = Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) := by
      have hd : dist p0 p2 ^ 2 = z ^ 2 + (p2 1 - p0 1) ^ 2 + (p2 2 - p0 2) ^ 2 := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hx0, hx2]; ring
      have hn : ‖v20‖ ^ 2 = dist p0 p2 ^ 2 - t ^ 2 * z ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v20, pt, Fin.sum_univ_three, hx0, hx2]
        rw [hd]; linear_combination z ^ 2 * hs2
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have hv02_eq : v02 = -v20 := by simp [v02, v20]
    have hv21_ne : v21 ≠ 0 := fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      simp [v21, pt, hx1, hx2] at this; rcases this with h | h <;> linarith
    have hv01_ne : v01 ≠ 0 := fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      simp [v01, pt, hx0, hx1] at this; rcases this with h | h <;> linarith
    have hv20_ne : v20 ≠ 0 := fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      simp [v20, pt, hx0, hx2] at this; nlinarith
    have hv02_ne : v02 ≠ 0 := by rw [hv02_eq]; exact neg_ne_zero.mpr hv20_ne
    have hprob : ∀ (w1 w2 : EuclideanSpace ℝ (Fin 3)),
        ∫ q : ℝ × ℝ, (γ1 {x | 0 ≤ x * w1 0 + q.1 * w1 1 + q.2 * w1 2 ∧
                              0 ≤ x * w2 0 + q.1 * w2 1 + q.2 * w2 2}).toReal ∂γ2 =
          (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, w1⟫ ∧ 0 ≤ ⟪u, w2⟫}).toReal := by
      intro w1 w2
      let U : Set (ℝ × (ℝ × ℝ)) :=
        {p | 0 ≤ p.1 * w1 0 + p.2.1 * w1 1 + p.2.2 * w1 2 ∧
             0 ≤ p.1 * w2 0 + p.2.1 * w2 1 + p.2.2 * w2 2}
      have hU : MeasurableSet U := by
        change MeasurableSet ({p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 * w1 0 + p.2.1 * w1 1 + p.2.2 * w1 2} ∩
          {p | 0 ≤ p.1 * w2 0 + p.2.1 * w2 1 + p.2.2 * w2 2})
        exact (measurableSet_le measurable_const (by fun_prop)).inter
          (measurableSet_le measurable_const (by fun_prop))
      have hpre : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, w1⟫ ∧ 0 ≤ ⟪u, w2⟫} = split ⁻¹' U := by
        ext u; simp only [mem_ofPred_eq, mem_preimage, U, split,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial, mul_comm]
      rw [hpre, ← Measure.map_apply hsplit_meas hU, sr_stdGaussian_split3]
      change _ = Measure.real (γ1.prod γ2) U
      rw [← integral_indicator_one hU,
        integral_prod_symm (fun p : ℝ × (ℝ × ℝ) => U.indicator 1 p) ((integrable_const (1 : ℝ)).indicator hU)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have hUq : MeasurableSet {x : ℝ | (x, q) ∈ U} := hU.preimage (measurable_id.prodMk measurable_const)
      change _ = ∫ x : ℝ, U.indicator (1 : ℝ × (ℝ × ℝ) → ℝ) (x, q) ∂γ1
      have hind : (fun x : ℝ => U.indicator (1 : ℝ × (ℝ × ℝ) → ℝ) (x, q)) =
          {x : ℝ | (x, q) ∈ U}.indicator 1 := by
        funext x; by_cases hx : (x, q) ∈ U <;> simp [hx]
      rw [hind, integral_indicator_one hUq]; rfl
    have hK_sub : ∫ q : ℝ × ℝ, K t q ∂γ2 =
        (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, v21⟫ ∧ 0 ≤ ⟪u, v20⟫}).toReal -
        (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, v01⟫ ∧ 0 ≤ ⟪u, v02⟫}).toReal := by
      have hint1 : Integrable (fun q : ℝ × ℝ => (γ1 {x | 0 ≤ s * (z / 2) * x + bF q ∧
          0 ≤ s * z * x + (bF q - aF q)}).toReal) γ2 := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
        · let S1 : Set ((ℝ × ℝ) × ℝ) := {w | 0 ≤ s * (z / 2) * w.2 + bF w.1 ∧ 0 ≤ s * z * w.2 + (bF w.1 - aF w.1)}
          have hS1 : MeasurableSet S1 := by
            change MeasurableSet ({w : (ℝ × ℝ) × ℝ | 0 ≤ s * (z / 2) * w.2 + bF w.1} ∩
              {w | 0 ≤ s * z * w.2 + (bF w.1 - aF w.1)})
            exact (measurableSet_le measurable_const (by unfold bF; fun_prop)).inter
              (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
          exact (measurable_measure_prodMk_left hS1).ennreal_toReal.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      have hint2 : Integrable (fun q : ℝ × ℝ => (γ1 {x | 0 ≤ s * (-z / 2) * x + aF q ∧
          0 ≤ s * (-z) * x + (aF q - bF q)}).toReal) γ2 := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
        · let S2 : Set ((ℝ × ℝ) × ℝ) := {w | 0 ≤ s * (-z / 2) * w.2 + aF w.1 ∧ 0 ≤ s * (-z) * w.2 + (aF w.1 - bF w.1)}
          have hS2 : MeasurableSet S2 := by
            change MeasurableSet ({w : (ℝ × ℝ) × ℝ | 0 ≤ s * (-z / 2) * w.2 + aF w.1} ∩
              {w | 0 ≤ s * (-z) * w.2 + (aF w.1 - bF w.1)})
            exact (measurableSet_le measurable_const (by unfold aF; fun_prop)).inter
              (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
          exact (measurable_measure_prodMk_left hS2).ennreal_toReal.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      change ∫ q : ℝ × ℝ, ((γ1 {x | 0 ≤ s * (z / 2) * x + bF q ∧ 0 ≤ s * z * x + (bF q - aF q)}).toReal -
        (γ1 {x | 0 ≤ s * (-z / 2) * x + aF q ∧ 0 ≤ s * (-z) * x + (aF q - bF q)}).toReal) ∂γ2 = _
      rw [integral_sub hint1 hint2, ← hprob v21 v20, ← hprob v01 v02]
      congr 1 <;> refine integral_congr_ae (ae_of_all _ fun q => ?_) <;>
        (dsimp only; congr 2; ext x; simp only [mem_ofPred_eq, v21, v20, v01, v02, pt, aF, bF, hx0, hx1, hx2];
         simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)
    rw [hK_sub, sr_gaussian_orthant_prob hv21_ne hv20_ne, sr_gaussian_orthant_prob hv01_ne hv02_ne]
    have hin1 : ⟪v21, v20⟫ = (‖v21‖ ^ 2 + ‖v20‖ ^ 2 - ‖v01‖ ^ 2) / 2 := by
      have : v21 - v20 = v01 := by simp [v21, v20, v01]
      have hsq := norm_sub_sq_real v21 v20; rw [this] at hsq; linarith
    have hin2 : ⟪v01, v02⟫ = (‖v01‖ ^ 2 + ‖v02‖ ^ 2 - ‖v21‖ ^ 2) / 2 := by
      have : v01 - v02 = v21 := by simp [v01, v02, v21]
      have hsq := norm_sub_sq_real v01 v02; rw [this] at hsq; linarith
    have hnv02 : ‖v02‖ = ‖v20‖ := by rw [hv02_eq, norm_neg]
    rw [hin1, hin2, hnv02, hnorm_v21, hnorm_v01, hnorm_v20]
    unfold srAngle
    have hdiv1 : (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) /
        (2 * Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) =
        (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) / 2 /
        (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) := by ring
    have hdiv2 : (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) /
        (2 * Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) =
        (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) / 2 /
        (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) := by ring
    rw [← hdiv1, ← hdiv2]; ring
  have hae_Ioo : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  rw [intervalIntegral.integral_congr_ae (hae_Ioo.mono fun t ht hmem => hK_eval t (ht hmem)),
    intervalIntegral.integral_div]
  unfold srPhi; ring

end GaussianHemisphere2

end Modular
end APSPResearch
