/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZtPar of the Egret APSP proof (verifier PR #444). -/
import Submission.OAI.Geometry.HyperbolicGroups.ConeData
set_option maxHeartbeats 1800000

/-!
# ZbChordTri (T2): supplementary angles at differentiability points (ModZt)

Let `P` be the `l`-point of a geodesic `[x, y]` in a CAT(0) space, `0 < l < 1`, and let
`f(μ) = d(z, [x,y](μ))²` be differentiable at `l`. Then, in the completed tangent cone at `P`,

`(1-l)·|log x - log z|² + l·|log y - log z|² ≤ l(1-l)·d(x,y)² + d(P,z)²`.

Together with the reverse inequality (`opposite_pairing`, i.e. CN in the cone) this says that
`log z` lies in the parallel set of the opposite pair `log x, log y` (supplementary angles).

The proof is metric. For each side `a ∈ {x, y}` apply CN at the `t`-point of `[P, z]` from the
`t`-point of `[P, a]`, which is a point of `[x, y]` (`zt_tangent_side`). Divide by `t²` and pass to
the limit with the one-sided derivative of `f`. The two first-order terms cancel in the weighted sum.
-/

namespace APSPResearch
namespace Modular

open Filter Topology UniformSpace
open OAI OAI.HyperbolicObstruction

section
variable {Y : Type*} [MetricSpace Y] (hY : CATZero Y)

theorem zt_dist_log_tendsto (P a b : Y) :
    Tendsto (fun t => dist (CATZero.segment hY P a t) (CATZero.segment hY P b t) / t)
      (𝓝[>] 0) (𝓝 (dist (TangentCone.log hY P a) (TangentCone.log hY P b))) := by
  have h := CATZero.tangentDist_tendsto hY P a b (r := 1) (s := 1) (by norm_num) (by norm_num)
  simp only [mul_one] at h
  convert h using 2
  rw [TangentCone.log, TangentCone.log, Completion.dist_eq]
  rfl

/-- One side of the tangent triangle: an upper bound from CN and the one-sided derivative. -/
theorem zt_tangent_side (x y z a : Y) {l h f' : ℝ}
    (hf : HasDerivAt (fun μ => dist z (CATZero.segment hY x y μ) ^ 2) f' l)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, CATZero.segment hY (CATZero.segment hY x y l) a t =
      CATZero.segment hY x y (l + h * t))
    (hPa : dist (CATZero.segment hY x y l) a = |h| * dist x y) :
    dist (TangentCone.log hY (CATZero.segment hY x y l) a)
        (TangentCone.log hY (CATZero.segment hY x y l) z) ^ 2 ≤
      h ^ 2 * dist x y ^ 2 + h * f' + dist z (CATZero.segment hY x y l) ^ 2 := by
  set P := CATZero.segment hY x y l
  set f := fun μ => dist z (CATZero.segment hY x y μ) ^ 2 with hfdef
  -- the slope along the side
  have hg : HasDerivAt (f ∘ fun t => l + h * t) (f' * h) 0 := by
    apply HasDerivAt.comp_of_eq (0 : ℝ) hf
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul h).const_add l
    · simp
  have hslope := hg.tendsto_slope_zero_right
  simp only [Function.comp_apply, zero_add, mul_zero, add_zero, smul_eq_mul] at hslope
  -- the comparison bound
  set F := fun t : ℝ => (1 - t) * (h ^ 2 * dist x y ^ 2) + t⁻¹ * (f (l + h * t) - f l) + f l
  have hF : Tendsto F (𝓝[>] 0) (𝓝 ((1 - 0) * (h ^ 2 * dist x y ^ 2) + f' * h + f l)) := by
    refine ((Tendsto.mul ?_ tendsto_const_nhds).add hslope).add tendsto_const_nhds
    exact ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := (zt_dist_log_tendsto hY P a z).pow 2
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (dist (CATZero.segment hY P a t) (CATZero.segment hY P z t) / t) ^ 2 ≤ F t := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with t ht0 ht1
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : t < 1 := ht1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0'.le, ht1'.le⟩
    have hcn := CATZero.segment_cn hY P z (CATZero.segment hY P a t) ht
    have hAP : dist (CATZero.segment hY P a t) P = t * (|h| * dist x y) := by
      rw [dist_comm, CATZero.segment_left hY P a ht, hPa]
    rw [hAP, dist_comm (CATZero.segment hY P a t) z, hseg t ht] at hcn
    change _ ≤ (1 - t) * (t * (|h| * dist x y)) ^ 2 + t * f (l + h * t) -
      t * (1 - t) * dist P z ^ 2 at hcn
    have hPz : dist P z ^ 2 = f l := by simp only [hfdef, P]; rw [dist_comm]
    rw [hPz] at hcn
    rw [div_pow, div_le_iff₀ (by positivity)]
    simp only [F]
    have habs : |h| ^ 2 = h ^ 2 := sq_abs h
    have e1 : (1 - t) * (t * (|h| * dist x y)) ^ 2 = (1 - t) * (h ^ 2 * dist x y ^ 2) * t ^ 2 := by
      rw [mul_pow, mul_pow, habs]; ring
    have e2 : t⁻¹ * (f (l + h * t) - f l) * t ^ 2 = t * (f (l + h * t) - f l) := by
      field_simp
    rw [add_mul, add_mul, e2, hseg t ht]
    nlinarith [e1]
  have := le_of_tendsto_of_tendsto hlim hF hle
  simp only [sub_zero, one_mul] at this
  have hfl : f l = dist z P ^ 2 := rfl
  rw [hfl] at this
  linarith

/-- **T2. Supplementary angles.** At a differentiability point the tangent triangle satisfies
the reverse CN inequality at the base point. -/
theorem zt_parallel_bound (x y z : Y) {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist z (CATZero.segment hY x y μ) ^ 2) f' l) :
    (1 - l) * dist (TangentCone.log hY (CATZero.segment hY x y l) x)
        (TangentCone.log hY (CATZero.segment hY x y l) z) ^ 2 +
      l * dist (TangentCone.log hY (CATZero.segment hY x y l) y)
        (TangentCone.log hY (CATZero.segment hY x y l) z) ^ 2 ≤
      l * (1 - l) * dist x y ^ 2 + dist (CATZero.segment hY x y l) z ^ 2 := by
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have hsx := zt_tangent_side hY x y z x (h := -l) hf
    (fun t ht => by
      have e := CATZero.segment_between hY x y (s := l) (u := 0) (t := t) hl
        ⟨le_rfl, zero_le_one⟩ ht
      rw [(CATZero.segment_spec hY x y).1] at e
      rw [e]; congr 1; ring)
    (by rw [dist_comm, CATZero.segment_left hY x y hl, abs_neg, abs_of_pos hl0])
  have hsy := zt_tangent_side hY x y z y (h := 1 - l) hf
    (fun t ht => by
      have e := CATZero.segment_between hY x y (s := l) (u := 1) (t := t) hl
        ⟨zero_le_one, le_rfl⟩ ht
      rw [(CATZero.segment_spec hY x y).2.1] at e
      rw [e]; congr 1; ring)
    (by rw [CATZero.segment_right hY x y hl, abs_of_pos (by linarith)])
  rw [dist_comm (CATZero.segment hY x y l) z]
  have h1 : 0 ≤ 1 - l := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsx h1, mul_le_mul_of_nonneg_left hsy hl0.le]

end

end Modular
end APSPResearch
