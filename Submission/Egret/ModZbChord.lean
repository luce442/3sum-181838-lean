/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZbChord of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZbFirstVar
set_option maxHeartbeats 1800000

/-!
# R2c-G2: the chord estimate (B.1) from a sector-and-chord statement (ModZb)

Liu's proof of (B.1) (Appendix geo, "One projection for all chord estimates"). Fix `i ≠ j`, take
`k` to be the third index, weights `wᵢ, wⱼ > 0` and `W = wᵢ + wⱼ`, and let `P` be the
`wⱼ/W`-point of the chord `[vᵢ, vⱼ]` in `T_O X`. Then:

* (sector) `o, vᵢ, vⱼ` span a flat sector, so `W⟨P,vₐ⟩ = wᵢ⟨vᵢ,vₐ⟩ + wⱼ⟨vⱼ,vₐ⟩` for `a = i, j`
  and `W²|P|² = |wᵢvᵢ + wⱼvⱼ|²`;
* (chord) the three logarithms at `P` lie in a flat half-plane. Their triangle has price at most 1,
  so its perimeter is at most 2. Its sides are `p ≤ d_j` and `q ≤ dᵢ`. Since the weighted mean is
  zero, `wᵢ d(P,vᵢ)² + wⱼ d(P,vⱼ)² + W d(P,v_k)² ≤ wᵢp² + wⱼq²`;
* first variation at `P`, which is a completed-cone point (`zb_wpairing_cone`, proved).

`ZbSectorChord` (open) packages the sector and the chord. `zbChordB1_of_sector` (proved) derives
(B.1) from it. The remaining step is pure algebra.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology
open OAI OAI.HyperbolicObstruction

/-- **Weighted first variation on the completed cone.** -/
theorem zb_wpairing_cone {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] (h : CATZero X)
    (o : X) (y : ι → X) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hmin : ∀ x : X, ∑ i, m i * dist o (y i) ^ 2 ≤ ∑ i, m i * dist x (y i) ^ 2)
    (v : TangentCone h o) :
    ∑ i, m i * (TangentCone.coneData h o).pairing v (TangentCone.log h o (y i)) ≤ 0 := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_le _ continuous_const
    unfold ConeData.pairing ConeData.normSq
    fun_prop
  | ih p =>
    simp_rw [TangentCone.pairing_ray_log]
    have e : ∑ i, m i * ((p.weight : ℝ) * CATZero.tangentPairing h o p.point (y i)) =
        (p.weight : ℝ) * ∑ i, m i * CATZero.tangentPairing h o p.point (y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos p.weight.coe_nonneg
      (zb_wpairing_nonpos h o y m hm hmin p.point)

/-! ## Index bookkeeping for `k = zbThird i j` -/

theorem zbThird_comm (i j : Fin 3) : zbThird j i = zbThird i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem zbThird_ne_left (i j : Fin 3) (h : i ≠ j) : zbThird i j ≠ i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

theorem zbThird_ne_right (i j : Fin 3) (h : i ≠ j) : zbThird i j ≠ j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

theorem zbThird_left (i j : Fin 3) (h : i ≠ j) : zbThird i (zbThird i j) = j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem zbThird_right (i j : Fin 3) (h : i ≠ j) : zbThird j (zbThird i j) = i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem zb_sum_three (i j : Fin 3) (h : i ≠ j) (F : Fin 3 → ℝ) :
    ∑ a, F a = F i + F j + F (zbThird i j) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {i, j, zbThird i j} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  rw [hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simpa using (zbThird_ne_right i j h).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h, (zbThird_ne_left i j h).symm⟩

theorem zbG_comm (r d : Fin 3 → ℝ) (i j : Fin 3) : zbG r d i j = zbG r d j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [zbG_ne r d h, zbG_ne r d (Ne.symm h), zbThird_comm]; ring

/-! ## The open geometric statement and the algebra -/

/-- **R2c-G3 (open): sector and chord.** At the `m`-barycenter, for `i ≠ j` and `wᵢ, wⱼ > 0`,
some point `P` of the cone (the `wⱼ/W`-point of the chord `[vᵢ,vⱼ]`) satisfies the flat-sector
relations and the flat chord-triangle bound. -/
def ZbSectorChord : Prop :=
  ∀ (Z : ZhouPlacement) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 → ∀ O : Z.X,
      (∀ Y : Z.X, ∑ i, m i * dist O (zbSites Z i) ^ 2 ≤ ∑ i, m i * dist Y (zbSites Z i) ^ 2) →
      ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
        ∃ P : TangentCone (zb_catZero Z.X) O,
          (wi + wj) * (TangentCone.coneData (zb_catZero Z.X) O).pairing P (zbLog Z O i) =
              wi * zbRad Z O i ^ 2 + wj * zbG (zbRad Z O) (zbConeSides Z O) i j ∧
          (wi + wj) * (TangentCone.coneData (zb_catZero Z.X) O).pairing P (zbLog Z O j) =
              wi * zbG (zbRad Z O) (zbConeSides Z O) i j + wj * zbRad Z O j ^ 2 ∧
          (wi + wj) ^ 2 * (TangentCone.coneData (zb_catZero Z.X) O).normSq P =
              wi ^ 2 * zbRad Z O i ^ 2 + 2 * wi * wj * zbG (zbRad Z O) (zbConeSides Z O) i j +
                wj ^ 2 * zbRad Z O j ^ 2 ∧
          ∃ p q : ℝ, 0 ≤ p ∧ p ≤ zbConeSides Z O j ∧ 0 ≤ q ∧ q ≤ zbConeSides Z O i ∧
            p + q + zbConeSides Z O (zbThird i j) ≤ 2 ∧
            wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
                (wi + wj) * dist P (zbLog Z O (zbThird i j)) ^ 2 ≤ wi * p ^ 2 + wj * q ^ 2

/-- The algebra of (B.1). -/
theorem zb_B1_alg (wi wj mi mj mk ri rj rk di dj Gij Pi Pj Pk N p q : ℝ)
    (hwi : 0 < wi) (hwj : 0 < wj) (hmk : 0 < mk)
    (h1 : (wi + wj) * Pi = wi * ri ^ 2 + wj * Gij)
    (h2 : (wi + wj) * Pj = wi * Gij + wj * rj ^ 2)
    (h3 : (wi + wj) ^ 2 * N = wi ^ 2 * ri ^ 2 + 2 * wi * wj * Gij + wj ^ 2 * rj ^ 2)
    (hc : wi * (N + ri ^ 2 - 2 * Pi) + wj * (N + rj ^ 2 - 2 * Pj) +
      (wi + wj) * (N + rk ^ 2 - 2 * Pk) ≤ wi * p ^ 2 + wj * q ^ 2)
    (hfv : mi * Pi + mj * Pj + mk * Pk ≤ 0) :
    wi * (dj ^ 2 - 2 * -(mi * ri ^ 2 + mj * Gij + mk * ((ri ^ 2 + rk ^ 2 - dj ^ 2) / 2)) / mk) +
        wj * (di ^ 2 - 2 * -(mi * Gij + mj * rj ^ 2 + mk * ((rj ^ 2 + rk ^ 2 - di ^ 2) / 2)) / mk) ≤
      wi * p ^ 2 + wj * q ^ 2 := by
  set W := wi + wj with hW
  have hW0 : 0 < W := by linarith
  have k1 : wi * Pi + wj * Pj = W * N := by
    have : W * (wi * Pi + wj * Pj) = W * (W * N) := by
      have e : W * (wi * Pi + wj * Pj) = wi * (W * Pi) + wj * (W * Pj) := by ring
      rw [e, h1, h2]; nlinarith [h3]
    exact mul_left_cancel₀ hW0.ne' this
  have hc' : wi * ri ^ 2 + wj * rj ^ 2 + W * rk ^ 2 - 2 * W * Pk ≤ wi * p ^ 2 + wj * q ^ 2 := by
    nlinarith [k1]
  have hA : wi * (dj ^ 2 - 2 * -(mi * ri ^ 2 + mj * Gij + mk * ((ri ^ 2 + rk ^ 2 - dj ^ 2) / 2)) / mk) +
      wj * (di ^ 2 - 2 * -(mi * Gij + mj * rj ^ 2 + mk * ((rj ^ 2 + rk ^ 2 - di ^ 2) / 2)) / mk) =
      wi * ri ^ 2 + wj * rj ^ 2 + W * rk ^ 2 +
        2 / mk * (mi * (W * Pi) + mj * (W * Pj)) := by
    rw [h1, h2]; field_simp; ring
  have hC : 2 / mk * (mi * (W * Pi) + mj * (W * Pj)) ≤ -2 * W * Pk := by
    have : mi * (W * Pi) + mj * (W * Pj) ≤ W * (-(mk * Pk)) := by nlinarith
    calc 2 / mk * (mi * (W * Pi) + mj * (W * Pj)) ≤ 2 / mk * (W * (-(mk * Pk))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = -2 * W * Pk := by field_simp
  rw [hA]; linarith

/-- **(B.1) from the sector-and-chord statement (proved).** -/
theorem zbChordB1_of_sector (hS : ZbSectorChord) : ZbChordB1 := by
  intro Z m hm hsum O hO i j hij wi wj hwi hwj
  obtain ⟨P, h1, h2, h3, p, q, hp0, hp, hq0, hq, hpq, hc⟩ := hS Z m hm hsum O hO i j hij wi wj hwi hwj
  refine ⟨p, q, hp0, hp, hq0, hq, hpq, ?_⟩
  set k := zbThird i j with hk
  set C := TangentCone.coneData (zb_catZero Z.X) O
  set r := zbRad Z O
  set d := zbConeSides Z O
  have hn : ∀ a, C.normSq (zbLog Z O a) = r a ^ 2 := fun a => TangentCone.normSq_log _ _ _
  have hd : ∀ a, dist P (zbLog Z O a) ^ 2 =
      C.normSq P + r a ^ 2 - 2 * C.pairing P (zbLog Z O a) := by
    intro a; rw [← hn a]; unfold ConeData.pairing; ring
  rw [hd, hd, hd] at hc
  have hfv := zb_wpairing_cone (zb_catZero Z.X) O (zbSites Z) m (fun a => (hm a).le) hO P
  rw [zb_sum_three i j hij] at hfv
  have hDi : zbD m r d i = -(m i * r i ^ 2 + m j * zbG r d i j +
      m k * ((r i ^ 2 + r k ^ 2 - d j ^ 2) / 2)) := by
    unfold zbD
    rw [zb_sum_three i j hij, zbG_self, zbG_ne r d (zbThird_ne_left i j hij).symm,
      zbThird_left i j hij]
    ring
  have hDj : zbD m r d j = -(m i * zbG r d i j + m j * r j ^ 2 +
      m k * ((r j ^ 2 + r k ^ 2 - d i ^ 2) / 2)) := by
    unfold zbD
    rw [zb_sum_three i j hij, zbG_self, zbG_ne r d (zbThird_ne_right i j hij).symm,
      zbThird_right i j hij, zbG_comm r d j i]
    ring
  rw [hDi, hDj]
  exact zb_B1_alg wi wj (m i) (m j) (m k) (r i) (r j) (r k) (d i) (d j) (zbG r d i j)
    (C.pairing P (zbLog Z O i)) (C.pairing P (zbLog Z O j)) (C.pairing P (zbLog Z O k))
    (C.normSq P) p q hwi hwj (hm k) h1 h2 h3 hc (by simpa [zbLog] using hfv)
end Modular
end APSPResearch
