/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound2Split of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound2Cone
set_option maxHeartbeats 1800000

/-!
# the cap checker CapSound2 (part 4): identity (2) and the radial split (ModSr2CapSound2Split)

Reference: `cap.md` §§2–3.

* `sr2CS2_eq2`: the change-of-center identity behind (2):
  `Σ μ_i r_i² = V(μ) + 𝒰(μ − m, μ − m) − (2β(μ) − β(m))·Y` (from (1) at `m` and at `q = μ − m`).
* `sr2CS2_split`: the radial split at a point `p0 ≠ o` of a CAT(0) cone (contact-era step 4 of
  `sr_contact_cell_exists`): a unit opposite pair `up, um` in `T_{p0}` with every logged site
  parallel and `⟨up, log v_k⟩ = (⟨p0, v_k⟩ − |p0|²)/|p0|`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Split

theorem sr2CS2_eq2 (s t μ m r d : Fin 3 → ℝ) (e : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hμ : μ 0 + μ 1 + μ 2 = 1) (hm : m 0 + m 1 + m 2 = 1) :
    ∑ i : Fin 3, μ i * r i ^ 2 = srV s t e μ + srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) -
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) *
        srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := by
  have h1 := sr_sum_loss_eq s t m r d e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm
  have h2 := sr_zeroSum_radSq s t m r d (fun i => μ i - m i) e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm
    (by linarith)
  simp only at h1 h2
  have hβ : ∀ k, srBeta t (fun i => μ i - m i) k = srBeta t μ k - srBeta t m k :=
    fun k => srBeta_sub t μ m k
  simp only [hβ] at h2
  have hV : srV s t e μ = srV s t e m +
      (∑ i : Fin 3, ∑ j : Fin 3, (μ i - m i) * srUEntry s t e i j * m j) +
      (∑ i : Fin 3, (μ i - m i) * srYSq t e i) -
      srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) := by
    have hs : ∀ i j, srUEntry s t e i j = srUEntry s t e j i := srUEntry_symm s t e
    simp only [srV, srUForm, Fin.sum_univ_three]
    rw [hs 1 0, hs 2 0, hs 2 1]
    ring
  have hL : ∑ k : Fin 3, srLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k =
      ∑ k : Fin 3, srBeta t m k * srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := rfl
  have hsplit : ∑ i : Fin 3, μ i * r i ^ 2 =
      ∑ i : Fin 3, m i * r i ^ 2 + ∑ i : Fin 3, (μ i - m i) * r i ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  rw [hsplit, h2]
  simp only [Fin.sum_univ_three] at h1 hL hV ⊢
  rw [hL] at h1
  nlinarith [h1, hV]

set_option maxHeartbeats 1600000 in
/-- **The radial split** at `p0 ≠ o` in a CAT(0) cone. -/
theorem sr2CS2_split {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (v : Fin 3 → TangentCone hX O) (p0 : TangentCone hX O)
    (hnp0 : 0 < dist (TangentCone.coneData hX O).vertex p0) :
    ∃ up um : TangentCone (TangentCone.catZero hX O) p0,
      (TangentCone.coneData (TangentCone.catZero hX O) p0).Opposite up um ∧
      (TangentCone.coneData (TangentCone.catZero hX O) p0).normSq up = 1 ∧
      (∀ k, (TangentCone.coneData (TangentCone.catZero hX O) p0).Parallel up um
        (TangentCone.log (TangentCone.catZero hX O) p0 (v k))) ∧
      ∀ k, (TangentCone.coneData (TangentCone.catZero hX O) p0).pairing up
        (TangentCone.log (TangentCone.catZero hX O) p0 (v k)) =
        ((TangentCone.coneData hX O).pairing p0 (v k) -
          dist (TangentCone.coneData hX O).vertex p0 ^ 2) /
          dist (TangentCone.coneData hX O).vertex p0 := by
  set hY1 := TangentCone.catZero hX O
  set T1 := TangentCone.coneData hX O
  set np0 := dist T1.vertex p0 with hnp
  set q0 := T1.vertex; set q2 := T1.scale 2 p0
  have hd_q0q2 : dist q0 q2 = 2 * np0 := by
    have h := T1.radial_metric 0 2 le_rfl (by norm_num) p0 p0; rw [T1.scale_zero, dist_self] at h
    exact (pow_left_inj₀ dist_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp
      (by simp only [q0, q2, np0]; linarith)
  have hd_p0q2 : dist p0 q2 = np0 := by
    have h := T1.radial_metric 1 2 zero_le_one (by norm_num) p0 p0; rw [T1.scale_one, dist_self] at h
    exact (pow_left_inj₀ dist_nonneg hnp0.le (by norm_num : 2 ≠ 0)).mp
      (by simp only [q2, np0]; linarith)
  have hmid : CATZero.mid hY1 q0 q2 = p0 :=
    (CATZero.eq_segment_of_dist hY1 (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by rw [hd_q0q2]; ring) (by rw [hd_p0q2, hd_q0q2]; ring)).symm
  set T2 := TangentCone.coneData hY1 p0
  set up := T2.scale (1 / np0) (TangentCone.log hY1 p0 q2)
  set um := T2.scale (1 / np0) (TangentCone.log hY1 p0 q0)
  have hmid_eq : ∀ x : TangentCone hX O,
      dist x (CATZero.mid hY1 q0 q2) ^ 2 =
        (dist x q0 ^ 2 + dist x q2 ^ 2) / 2 - dist q0 q2 ^ 2 / 4 := by
    intro x; rw [hmid, dist_comm x q0]
    have h1 := T1.radial_metric 1 2 zero_le_one (by norm_num) x p0; rw [T1.scale_one] at h1
    have h2 := T1.radial_metric 0 2 le_rfl (by norm_num) p0 p0; rw [T1.scale_zero, dist_self] at h2
    simp only [q0, q2]; linarith
  have hop_raw : T2.Opposite (TangentCone.log hY1 p0 q2) (TangentCone.log hY1 p0 q0) := by
    have h := (TangentCone.opposite_mid_logs hY1 q0 q2).symm; rwa [hmid] at h
  have hnq2 : T2.normSq (TangentCone.log hY1 p0 q2) = np0 ^ 2 := by
    rw [TangentCone.normSq_log, hd_p0q2]
  have hop_u : T2.Opposite up um :=
    ⟨by rw [T2.normSq_scale (by positivity), T2.normSq_scale (by positivity), hop_raw.1],
     by rw [T2.pairing_scale (by positivity) (by positivity), hop_raw.2,
       T2.normSq_scale (by positivity)]; ring⟩
  have hu1 : T2.normSq up = 1 := by
    rw [T2.normSq_scale (by positivity), hnq2]; field_simp [hnp0.ne']
  refine ⟨up, um, hop_u, hu1, fun k => ?_, fun k => ?_⟩
  · have hm := (TangentCone.midpoint_equality_parallel hY1 (v k) q0 q2 (hmid_eq (v k))).1
    rw [hmid] at hm
    unfold ConeData.Parallel at hm ⊢
    rw [T2.pairing_scale_left (by positivity), T2.pairing_scale_left (by positivity), ← mul_add,
      add_comm, hm, mul_zero]
  · have hm := TangentCone.midpoint_equality_parallel hY1 (v k) q0 q2 (hmid_eq (v k))
    rw [hmid] at hm
    rw [T2.pairing_scale_left (by positivity)]
    unfold ConeData.pairing
    rw [hnq2, TangentCone.normSq_log, dist_comm (TangentCone.log hY1 p0 q2), hm.2.2]
    have h1 := T1.radial_metric 1 2 zero_le_one (by norm_num) (v k) p0
    rw [T1.scale_one] at h1
    have hP := T1.dist_sq p0 (v k)
    rw [dist_comm (v k) p0] at h1
    simp only [q2, np0, ConeData.normSq] at h1 hP ⊢
    have hnum : (dist T1.vertex p0 ^ 2 + dist p0 (v k) ^ 2 - dist (v k) (T1.scale 2 p0) ^ 2) / 2 =
        T1.pairing p0 (v k) - dist T1.vertex p0 ^ 2 := by
      have : dist (v k) (T1.scale 2 p0) ^ 2 =
          2 * dist p0 (v k) ^ 2 - dist T1.vertex (v k) ^ 2 + 2 * dist T1.vertex p0 ^ 2 := by
        linarith
      linarith
    have hP2 : T1.pairing p0 (v k) =
        (dist T1.vertex p0 ^ 2 + dist T1.vertex (v k) ^ 2 - dist p0 (v k) ^ 2) / 2 := by
      linarith
    rw [hnum, hP2]; ring

end Sr2CS2Split

end Modular
end APSPResearch
