/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZbBary of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModPrice
import Submission.OAI.Geometry.HyperbolicGroups.TangentCone
set_option maxHeartbeats 1800000

/-!
# R2c-1: weighted barycenters in a complete CAT(0) space (ModZb)

`modCat0_barycenter_done`: existence by the complete-space direct method
(`HyperbolicObstruction.strongly_convex_minimum`, OAISpec), uniqueness by the variance
inequality (`strongly_convex_variance`). Also: `IsCAT0` (midpoint CN) plus completeness gives
OAI's whole-segment `CATZero` (`HyperbolicObstruction.catZero_of_midpoints`).
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI OAI.HyperbolicObstruction

/-- A chosen CN midpoint. -/
noncomputable def zbMid {X : Type} [MetricSpace X] [IsCAT0 X] (x y : X) : X :=
  (IsCAT0.midpoint x y).choose

theorem zbMid_spec {X : Type} [MetricSpace X] [IsCAT0 X] (x y : X) :
    dist x (zbMid x y) = dist x y / 2 ∧ dist (zbMid x y) y = dist x y / 2 ∧
      ∀ z : X, dist z (zbMid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (IsCAT0.midpoint x y).choose_spec

/-- Complete midpoint-CN spaces are CAT(0) in OAI's whole-segment form. -/
theorem zb_catZero (X : Type) [MetricSpace X] [CompleteSpace X] [IsCAT0 X] : CATZero X :=
  HyperbolicObstruction.catZero_of_midpoints zbMid (fun x y => (zbMid_spec x y).1)
    (fun x y z => (zbMid_spec x y).2.2 z)

/-- The weighted squared-distance functional is strongly convex along midpoints. -/
theorem zb_weighted_mid {X : Type} [MetricSpace X] [IsCAT0 X] {k : ℕ} (x : Fin k → X)
    (m : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i) (a b : X) :
    ∑ i, m i * dist (zbMid a b) (x i) ^ 2 ≤
      (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 -
        (∑ i, m i) * dist a b ^ 2 / 4 := by
  have h : ∀ i, m i * dist (zbMid a b) (x i) ^ 2 ≤
      (m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4 := by
    intro i
    have := mul_le_mul_of_nonneg_left ((zbMid_spec a b).2.2 (x i)) (hm i)
    rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at this
    linarith
  calc _ ≤ ∑ i, ((m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4) :=
        Finset.sum_le_sum fun i _ => h i
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.sum_mul]

/-- **R2c-1.** Unique weighted barycenter. -/
theorem modCat0_barycenter_done {X : Type} [MetricSpace X] [CompleteSpace X] [IsCAT0 X]
    (k : ℕ) (x : Fin k → X) (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) (hk : 0 < k) :
    ∃! O : X, ∀ Y : X, ∑ i, m i * dist O (x i) ^ 2 ≤ ∑ i, m i * dist Y (x i) ^ 2 := by
  have : Nonempty X := ⟨x ⟨0, hk⟩⟩
  set W := ∑ i, m i with hWdef
  have hW : 0 < W := Finset.sum_pos (fun i _ => hm i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let F : X → ℝ := fun z => (∑ i, m i * dist z (x i) ^ 2) / W
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hb : BddBelow (Set.range F) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) hW.le⟩
  have hc : ∀ a b, F (zbMid a b) ≤ (F a + F b) / 2 - dist a b ^ 2 / 4 := by
    intro a b
    have h := zb_weighted_mid x m (fun i => (hm i).le) a b
    dsimp only [F]
    rw [div_le_iff₀ hW]
    have : ((∑ i, m i * dist a (x i) ^ 2) / W + (∑ i, m i * dist b (x i) ^ 2) / W) / 2 * W =
        (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 := by
      field_simp
    rw [sub_mul, this]
    linarith
  obtain ⟨p, hp⟩ := HyperbolicObstruction.strongly_convex_minimum zbMid F hF hb hc
  have hv := HyperbolicObstruction.strongly_convex_variance zbMid (fun a b => (zbMid_spec a b).1)
    F hc p hp
  have hpF : ∀ Y, ∑ i, m i * dist p (x i) ^ 2 ≤ ∑ i, m i * dist Y (x i) ^ 2 := by
    intro Y
    have := hp Y
    dsimp only [F] at this
    exact (div_le_div_iff_of_pos_right hW).1 this
  refine ⟨p, hpF, fun q hq => ?_⟩
  have h1 := hv q
  have h2 : F q ≤ F p := div_le_div_of_nonneg_right (hq p) hW.le
  have : dist p q ^ 2 ≤ 0 := by linarith
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact (dist_eq_zero.1 this).symm

end Modular
end APSPResearch
