/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound2Rows of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2Hemi
import Submission.Egret.ModSr2CapSound6
set_option maxHeartbeats 1800000

/-!
# the cap checker CapSound2 (part 1): the rows (8) at one barycenter level (ModSr2CapSound2Rows)

Reference: `cap.md` §6, modeled on the second half of the contact-era
`sr_contact_cell_from_secondBary` (ModSrContactBridge).

`sr2CS2_rows`: at a barycenter `p0` (masses `n`) of a triple `v` in a CAT(0) space `Y` with prices
`H` (`H.diagonal v ≤ 1`), if (7) holds at **every** differentiability chord contact of the logged
triple `w = log_{p0} v` (hypothesis `h7`), then the divided loss vector `Y'` of the level satisfies
`Y' ≥ 0` and (8): `G·b(N) ≤ M(N)·Y'` for `N = β(n)`, `G = e t₀ t₁ t₂` (`sr2b`, `sr2M` of
ModSr2CapSound6).

The level is generic: route 1 of §6 applies it at the second barycenter `p0` of the original
triple in `T_O X`, route 2 one level higher (the recentred barycenter in `T_{p0}(T_O X)`). The
hypothesis `h7` is supplied by the angular/plane/corner algebra (`ModSr2CapSound2Seven`) from the
common `ζ` of `sr2Hemi_zeta_routes`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Rows

/-- The side lengths of the logged triple at a chord contact `c` (opposite vertices 0, 1, 2). -/
noncomputable def sr2CS2_cl {W : Type} [MetricSpace W] (hW : CATZero W) (w : Fin 3 → W)
    (c : SrDiffContact hW w) (a : Fin 3) : ℝ :=
  let P := CATZero.segment hW (w c.i) (w c.j) c.l
  match a with
  | 0 => dist (TangentCone.log hW P (w 1)) (TangentCone.log hW P (w 2))
  | 1 => dist (TangentCone.log hW P (w 0)) (TangentCone.log hW P (w 2))
  | 2 => dist (TangentCone.log hW P (w 0)) (TangentCone.log hW P (w 1))

set_option maxHeartbeats 3200000 in
/-- **(8) at one level.** -/
theorem sr2CS2_rows {Y : Type} [MetricSpace Y] (hY : CATZero Y)
    (H : SpectralPlacementPrices ℚ Y) (v : Fin 3 → Y) (hdiag : H.diagonal {v 0, v 1, v 2} ≤ 1)
    (p0 : Y) (n : Fin 3 → ℝ) (hn0 : ∀ a, 0 < n a) (hn1 : n 0 + n 1 + n 2 = 1)
    (hmin : ∀ y : Y, ∑ a, n a * dist p0 (v a) ^ 2 ≤ ∑ a, n a * dist y (v a) ^ 2)
    (s t W : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e)
    (ht0 : ∀ a, 0 < t a) (hN0 : ∀ a, 0 < srBeta t n a) (hW1 : ∀ a, W a < 1)
    (hd'_le_s : dist (TangentCone.log hY p0 (v 1)) (TangentCone.log hY p0 (v 2)) ≤ s 0 ∧
                dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 2)) ≤ s 1 ∧
                dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 1)) ≤ s 2)
    (h7 : ∀ c : SrDiffContact (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)),
      1 ≤ (1 - W 0) * srF (s 0) e (t 0)
            (s 0 - sr2CS2_cl (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)) c 0) +
          (1 - W 1) * srF (s 1) e (t 1)
            (s 1 - sr2CS2_cl (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)) c 1) +
          (1 - W 2) * srF (s 2) e (t 2)
            (s 2 - sr2CS2_cl (TangentCone.catZero hY p0) (fun a => TangentCone.log hY p0 (v a)) c 2)) :
    let r' : Fin 3 → ℝ := fun a => dist p0 (v a)
    let d' : Fin 3 → ℝ := ![dist (TangentCone.log hY p0 (v 1)) (TangentCone.log hY p0 (v 2)),
                            dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 2)),
                            dist (TangentCone.log hY p0 (v 0)) (TangentCone.log hY p0 (v 1))]
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    (∀ k, 0 ≤ Y' k) ∧
      ∀ k, (e * t 0 * t 1 * t 2) * sr2b W (srBeta t n) k ≤ ∑ c, sr2M W (srBeta t n) k c * Y' c := by
  intro r' d' Y'
  set hY2 := TangentCone.catZero hY p0 with hY2def
  set w : Fin 3 → TangentCone hY p0 := fun a => TangentCone.log hY p0 (v a)
  set D' := zbD n r' d'
  obtain ⟨_, hlam, hY0⟩ := sr_barycenter_divLoss_nonneg hY H v hdiag p0 n hn0 hn1 hmin
    s t e he he0 hs0 hs1 ht ht0 hN0 hd'_le_s
  refine ⟨hY0, ?_⟩
  -- For each distinct `(k, i, j)`, pass `(B.1)` and `(7)` to a compactness limit along `sr_diff_seq`.
  have hch : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d' j ∧ 0 ≤ q ∧ q ≤ d' i ∧
        ((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
        ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k) ≤
        ((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2 ∧
        1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
            (1 - W j) * srF (s j) e (t j) (s j - p) +
            (1 - W k) * srF (s k) e (t k) (s k - d' k) := by
    intro k i j hki hkj hij
    set wi := (1 - W j) / t j
    set wj := (1 - W i) / t i
    have hwi : 0 < wi := div_pos (by linarith [hW1 j]) (ht0 j)
    have hwj : 0 < wj := div_pos (by linarith [hW1 i]) (ht0 i)
    set l := wj / (wi + wj)
    have hl0 : 0 < l := div_pos hwj (by linarith)
    have hl1 : l < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    obtain ⟨μ, f', hμ, hμ_lim, hfd⟩ := sr_diff_seq hY2 (w i) (w j) (w k) hl0 hl1
    have hd_pair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → dist (w a) (w b) = d' c := by
      intro a b c hab hac hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
        simp only [d', w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
    have hd_ik : dist (w i) (w k) = d' j := hd_pair i k j hki.symm hij hkj
    have hd_jk : dist (w j) (w k) = d' i := hd_pair j k i hkj.symm hij.symm hki
    have hd_ij : dist (w i) (w j) = d' k := hd_pair i j k hij hki.symm hkj.symm
    let cn : ℕ → SrDiffContact hY2 w := fun m =>
      ⟨i, j, k, hij, hki.symm, hkj.symm, μ m, f' m, (hμ m).1, (hμ m).2, hfd m⟩
    let cP : SrDiffContact hY2 w → TangentCone hY p0 := fun c =>
      CATZero.segment hY2 (w c.i) (w c.j) c.l
    let pn : ℕ → ℝ := fun m =>
      dist (TangentCone.log hY2 (cP (cn m)) (w i)) (TangentCone.log hY2 (cP (cn m)) (w k))
    let qn : ℕ → ℝ := fun m =>
      dist (TangentCone.log hY2 (cP (cn m)) (w j)) (TangentCone.log hY2 (cP (cn m)) (w k))
    have hpn_bd : ∀ m, 0 ≤ pn m ∧ pn m ≤ d' j := fun m =>
      ⟨dist_nonneg, (TangentCone.dist_log_le hY2 (cP (cn m)) (w i) (w k)).trans_eq hd_ik⟩
    have hqn_bd : ∀ m, 0 ≤ qn m ∧ qn m ≤ d' i := fun m =>
      ⟨dist_nonneg, (TangentCone.dist_log_le hY2 (cP (cn m)) (w j) (w k)).trans_eq hd_jk⟩
    have hchord_n : ∀ m,
        (1 - μ m) * dist (cP (cn m)) (w i) ^ 2 + μ m * dist (cP (cn m)) (w j) ^ 2 +
          dist (cP (cn m)) (w k) ^ 2 ≤ (1 - μ m) * pn m ^ 2 + μ m * qn m ^ 2 :=
      fun m => sr_contact_chord_le hY2 (w i) (w j) (w k) (hμ m).1 (hμ m).2
    have h5_n : ∀ m,
        1 ≤ (1 - W i) * srF (s i) e (t i) (s i - qn m) +
            (1 - W j) * srF (s j) e (t j) (s j - pn m) +
            (1 - W k) * srF (s k) e (t k) (s k - d' k) := fun m => by
      have h5m := h7 (cn m)
      have hdk_eq : dist (TangentCone.log hY2 (cP (cn m)) (w i))
          (TangentCone.log hY2 (cP (cn m)) (w j)) = d' k := by
        have e := TangentCone.log_dist_on_segment hY2 (w i) (w j) (v := μ m) (s := 0) (u := 1)
          ⟨(hμ m).1.le, (hμ m).2.le⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        rw [(CATZero.segment_spec hY2 (w i) (w j)).1,
          (CATZero.segment_spec hY2 (w i) (w j)).2.1] at e
        exact e.trans hd_ij
      have e0 : sr2CS2_cl hY2 w (cn m) 0 = dist (TangentCone.log hY2 (cP (cn m)) (w 1))
          (TangentCone.log hY2 (cP (cn m)) (w 2)) := rfl
      have e1 : sr2CS2_cl hY2 w (cn m) 1 = dist (TangentCone.log hY2 (cP (cn m)) (w 0))
          (TangentCone.log hY2 (cP (cn m)) (w 2)) := rfl
      have e2 : sr2CS2_cl hY2 w (cn m) 2 = dist (TangentCone.log hY2 (cP (cn m)) (w 0))
          (TangentCone.log hY2 (cP (cn m)) (w 1)) := rfl
      rw [e0, e1, e2] at h5m
      have hsym : ∀ a b : Fin 3,
          dist (TangentCone.log hY2 (cP (cn m)) (w a)) (TangentCone.log hY2 (cP (cn m)) (w b)) =
          dist (TangentCone.log hY2 (cP (cn m)) (w b)) (TangentCone.log hY2 (cP (cn m)) (w a)) :=
        fun _ _ => dist_comm _ _
      have s01 := hsym 0 1
      have s02 := hsym 0 2
      have s12 := hsym 1 2
      simp only [pn, qn]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [ne_eq, not_true_eq_false] at hki hkj hij <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h5m hdk_eq s01 s02 s12 ⊢ <;>
        (try rw [← s01] at hdk_eq) <;> (try rw [← s02] at hdk_eq) <;> (try rw [← s12] at hdk_eq) <;>
        (try rw [← s01]) <;> (try rw [← s02]) <;> (try rw [← s12]) <;>
        (try rw [hdk_eq] at h5m) <;> linarith
    obtain ⟨⟨p, q⟩, ⟨⟨hp0, hq0⟩, ⟨hp1, hq1⟩⟩, φ, hφ, hlim⟩ :=
      (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (d' j, d' i))).tendsto_subseq
        (x := fun m => (pn m, qn m))
        (fun m => ⟨⟨(hpn_bd m).1, (hqn_bd m).1⟩, ⟨(hpn_bd m).2, (hqn_bd m).2⟩⟩)
    have hplim : Tendsto (fun m => pn (φ m)) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
    have hqlim : Tendsto (fun m => qn (φ m)) atTop (𝓝 q) := (continuous_snd.tendsto _).comp hlim
    have hμ_sub : Tendsto (fun m => μ (φ m)) atTop (𝓝 l) := hμ_lim.comp hφ.tendsto_atTop
    have hseg_lim : Tendsto (fun m => cP (cn (φ m))) atTop
        (𝓝 (CATZero.segment hY2 (w i) (w j) l)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμ_sub (ε / (dist (w i) (w j) + 1)) (by positivity)
      refine ⟨N, fun m hm => ?_⟩
      have h1 := (CATZero.segment_spec hY2 (w i) (w j)).2.2 (μ (φ m))
        ⟨(hμ (φ m)).1.le, (hμ (φ m)).2.le⟩ l ⟨hl0.le, hl1.le⟩
      have h2 := hN m hm; rw [Real.dist_eq] at h2
      calc dist (cP (cn (φ m))) (CATZero.segment hY2 (w i) (w j) l)
          = |μ (φ m) - l| * dist (w i) (w j) := h1
        _ ≤ |μ (φ m) - l| * (dist (w i) (w j) + 1) := by nlinarith [abs_nonneg (μ (φ m) - l)]
        _ < (ε / (dist (w i) (w j) + 1)) * (dist (w i) (w j) + 1) :=
            mul_lt_mul_of_pos_right h2 (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hchord_lim :
        (1 - l) * dist (CATZero.segment hY2 (w i) (w j) l) (w i) ^ 2 +
          l * dist (CATZero.segment hY2 (w i) (w j) l) (w j) ^ 2 +
          dist (CATZero.segment hY2 (w i) (w j) l) (w k) ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 :=
      le_of_tendsto_of_tendsto
        ((((tendsto_const_nhds.sub hμ_sub).mul ((hseg_lim.dist tendsto_const_nhds).pow 2)).add
          (hμ_sub.mul ((hseg_lim.dist tendsto_const_nhds).pow 2))).add
          ((hseg_lim.dist tendsto_const_nhds).pow 2))
        (((tendsto_const_nhds.sub hμ_sub).mul (hplim.pow 2)).add (hμ_sub.mul (hqlim.pow 2)))
        (Eventually.of_forall fun m => hchord_n (φ m))
    have h5_lim :
        1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
            (1 - W j) * srF (s j) e (t j) (s j - p) +
            (1 - W k) * srF (s k) e (t k) (s k - d' k) := by
      have hcontF : ∀ a : Fin 3, Continuous (fun x : ℝ => srF (s a) e (t a) x) := fun a => by
        unfold srF; fun_prop
      exact ge_of_tendsto
        (((tendsto_const_nhds.mul ((hcontF i).tendsto _ |>.comp (tendsto_const_nhds.sub hqlim))).add
          (tendsto_const_nhds.mul ((hcontF j).tendsto _ |>.comp (tendsto_const_nhds.sub hplim)))).add
          tendsto_const_nhds)
        (Eventually.of_forall fun m => h5_n (φ m))
    exact ⟨p, q, hp0, hp1, hq0, hq1,
      sr_B1_from_chord hY v p0 n hn0 hmin hki hkj hij hwi hwj hchord_lim, h5_lim⟩
  have hd'0 : ∀ a, 0 ≤ d' a := fun a => by fin_cases a <;> exact dist_nonneg
  have hd's : ∀ a, d' a ≤ s a := fun a => by
    fin_cases a; exact hd'_le_s.1; exact hd'_le_s.2.1; exact hd'_le_s.2.2
  refine sr2Rows_of_retained' W (srBeta t n) Y' _ fun k i j hki hkj hij => ?_
  obtain ⟨p, q, hp0, hp, hq0, hq, hB1, h5⟩ := hch k i j hki hkj hij
  exact sr_retained_side s t n D' (fun a => s a ^ 2 - d' a ^ 2) d' W e p q k i j hki hkj hij
    he0 ht0 hN0 hW1 (fun _ => rfl) hd'0 hd's hp0 hp hq0 hq (hlam k i j hki hkj hij) hB1 h5

end Sr2CS2Rows

end Modular
end APSPResearch
