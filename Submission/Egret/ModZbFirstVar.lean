/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZbFirstVar of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZbVar
import Submission.OAI.Geometry.HyperbolicGroups.CATZeroFurther
set_option maxHeartbeats 1800000

/-!
# R2c-G, first part: weighted first variation and the Gram data at the barycenter (ModZb)

* `zb_wpairing_nonpos`: weighted first variation `Σ mᵢ ⟨z, yᵢ⟩_O ≤ 0` at a weighted
  squared-distance minimizer (the weighted form of OAI `tangentPairing_sum_nonpos_of_minimum`).
* `zbConeSides Z O`: the cone sides `d_k = d(log Xᵢ, log Xⱼ)` in `T_O X` (`X₀=A, X₁=C, X₂=B`).
* `ZbChordB1` (open): the chord estimate (B.1) for these sides at the barycenter.
* `zbChordExists_of_B1` (proved): `ZbChordB1 → ZbChordExists`; with it
  `modSharePrice_le_of_B1 : ZbChordB1 → type_of% @modSharePrice_le`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology
open OAI OAI.HyperbolicObstruction

/-- **Weighted first variation** at a weighted squared-distance minimizer. -/
theorem zb_wpairing_nonpos {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] (h : CATZero X)
    (o : X) (y : ι → X) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hmin : ∀ x : X, ∑ i, m i * dist o (y i) ^ 2 ≤ ∑ i, m i * dist x (y i) ^ 2) (z : X) :
    ∑ i, m i * CATZero.tangentPairing h o z (y i) ≤ 0 := by
  set M := ∑ i, m i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hm i
  have hbound (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
      (∑ i, m i * CATZero.radialPairing h o z (y i) a 1) ≤ a * M * dist o z ^ 2 / 2 := by
    have he (i : ι) : dist (CATZero.segment h o z a) (y i) ^ 2 =
        a ^ 2 * dist o z ^ 2 + dist o (y i) ^ 2 -
          2 * a * CATZero.radialPairing h o z (y i) a 1 := by
      dsimp [CATZero.radialPairing]
      rw [(CATZero.segment_spec h o (y i)).2.1]
      field_simp [ha.1.ne']
      ring
    have hm' := hmin (CATZero.segment h o z a)
    simp_rw [he] at hm'
    have e : ∑ i, m i * (a ^ 2 * dist o z ^ 2 + dist o (y i) ^ 2 -
          2 * a * CATZero.radialPairing h o z (y i) a 1) =
        a ^ 2 * dist o z ^ 2 * M + ∑ i, m i * dist o (y i) ^ 2 -
          2 * a * ∑ i, m i * CATZero.radialPairing h o z (y i) a 1 := by
      simp only [M, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e] at hm'
    apply (mul_le_mul_iff_of_pos_left ha.1).mp
    nlinarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hlim := tendsto_finsetSum Finset.univ
    (fun i _ => (CATZero.radialPairing_endpoint_tendsto h o z (y i)).const_mul (m i))
  have hr : Tendsto (fun t : ℝ => t ^ 2 * M * dist o z ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht.pow 2).mul_const M).mul_const (dist o z ^ 2)).div_const 2
  apply le_of_tendsto_of_tendsto hlim hr
  filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht0 ht1
  exact hbound (t ^ 2) ⟨sq_pos_of_pos ht0, by nlinarith⟩

section Gram
variable (Z : ZhouPlacement)

/-- The sites in Liu's order `X₀ = A, X₁ = C, X₂ = B`. -/
def zbSites : Fin 3 → Z.X := ![Z.A, Z.C, Z.B]

/-- The logarithms of the sites at `O`. -/
noncomputable def zbLog (O : Z.X) (i : Fin 3) : TangentCone (zb_catZero Z.X) O :=
  TangentCone.log (zb_catZero Z.X) O (zbSites Z i)

/-- Cone sides: `d_k = d(log Xᵢ, log Xⱼ)` for `{i,j,k} = {0,1,2}`. -/
noncomputable def zbConeSides (O : Z.X) : Fin 3 → ℝ :=
  ![dist (zbLog Z O 1) (zbLog Z O 2), dist (zbLog Z O 0) (zbLog Z O 2),
    dist (zbLog Z O 0) (zbLog Z O 1)]

/-- Distances from `O` to the sites. -/
noncomputable def zbRad (O : Z.X) : Fin 3 → ℝ := fun i => dist O (zbSites Z i)

theorem zbG_pairing (O : Z.X) (i j : Fin 3) :
    zbG (zbRad Z O) (zbConeSides Z O) i j =
      (TangentCone.coneData (zb_catZero Z.X) O).pairing (zbLog Z O i) (zbLog Z O j) := by
  have hn : ∀ k, (TangentCone.coneData (zb_catZero Z.X) O).normSq (zbLog Z O k) =
      zbRad Z O k ^ 2 := fun k => TangentCone.normSq_log _ _ _
  unfold ConeData.pairing
  rw [hn, hn]
  by_cases hij : i = j
  · subst hij; rw [zbG_self, dist_self]; ring
  · rw [zbG_ne _ _ hij]
    congr 2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl |
      exact congrArg (· ^ 2) (dist_comm _ _)

end Gram

/-- **R2c-G2 (open): the chord estimate (B.1)** at the `m`-barycenter, for the cone sides. -/
def ZbChordB1 : Prop :=
  ∀ (Z : ZhouPlacement) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 → ∀ O : Z.X,
      (∀ Y : Z.X, ∑ i, m i * dist O (zbSites Z i) ^ 2 ≤ ∑ i, m i * dist Y (zbSites Z i) ^ 2) →
      ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
        ∃ p q : ℝ, 0 ≤ p ∧ p ≤ zbConeSides Z O j ∧ 0 ≤ q ∧ q ≤ zbConeSides Z O i ∧
          p + q + zbConeSides Z O (zbThird i j) ≤ 2 ∧
          wi * (zbConeSides Z O j ^ 2 -
              2 * zbD m (zbRad Z O) (zbConeSides Z O) i / m (zbThird i j)) +
            wj * (zbConeSides Z O i ^ 2 -
              2 * zbD m (zbRad Z O) (zbConeSides Z O) j / m (zbThird i j)) ≤
            wi * p ^ 2 + wj * q ^ 2

/-- **`ZbChordExists` from (B.1) (proved):** barycenter, first variation, `log` 1-Lipschitz. -/
theorem zbChordExists_of_B1 (hB : ZbChordB1) : ZbChordExists := by
  intro Z m hm hsum
  have hk : 0 < Fintype.card (Fin 3) := by simp
  obtain ⟨O, hO, -⟩ := modCat0_barycenter_done 3 (zbSites Z) m hm (by norm_num)
  have hX := zb_catZero Z.X
  refine ⟨O, zbConeSides Z O, ?_, ?_, ?_, ?_⟩
  · exact (TangentCone.dist_log_le (zb_catZero Z.X) O Z.C Z.B).trans_eq (dist_comm _ _)
  · exact TangentCone.dist_log_le (zb_catZero Z.X) O Z.A Z.B
  · exact TangentCone.dist_log_le (zb_catZero Z.X) O Z.A Z.C
  have hr : (![dist O Z.A, dist O Z.C, dist O Z.B] : Fin 3 → ℝ) = zbRad Z O := by
    funext i; fin_cases i <;> rfl
  rw [hr]
  refine ⟨fun i => dist_nonneg, fun k => by fin_cases k <;> exact dist_nonneg, fun i => ?_,
    hB Z m hm hsum O hO⟩
  unfold zbD
  simp_rw [zbG_pairing]
  have := zb_wpairing_nonpos (zb_catZero Z.X) O (zbSites Z) m (fun i => (hm i).le) hO
    (zbSites Z i)
  simp_rw [← TangentCone.pairing_log] at this
  have e : ∑ j, (TangentCone.coneData (zb_catZero Z.X) O).pairing (zbLog Z O i) (zbLog Z O j) *
      m j = ∑ j, m j * (TangentCone.coneData (zb_catZero Z.X) O).pairing
        (TangentCone.log (zb_catZero Z.X) O (zbSites Z i))
        (TangentCone.log (zb_catZero Z.X) O (zbSites Z j)) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  linarith
end Modular
end APSPResearch
