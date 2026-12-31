/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound2Cone of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound2Rows
import Submission.Egret.ModSr2CapSound2Seven
set_option maxHeartbeats 1800000

/-!
# the cap checker CapSound2 (part 3): the contradiction in a radially split second cone (ModSr2CapSound2Cone)

Reference: `cap.md` §§4–6, modeled on the contact-era
`sr_contact_cell_from_secondBary` (ModSrContactBridge).

At the second barycenter `p0` (masses `n`) in `Y1 = T_O X`, with the horizontal line split off
(`up`, `um`, coordinates `(−z/2, 0, z/2)`), `sr2CS2_cone` derives `False` from:

* the hemisphere `ζ` (`sr2Hemi_zeta`, the cap checker) — one scalar for **all** contacts of both routes;
* the angular data of the leaf (`f s₁² ≤ z²`, `c ≤ √f·b`, `U ≥ 1/(bI)`, `α ≤ I²/6`) and, for
  each sign, coefficients `W` with the corner predicate `Sr2CornerRealK k` (`k`: `sum_clip`) and one of the two
  dual exclusions `Sr2CS2Excl` (route 1: `(N, w)`; route 2: `(w, N)` after recentring at the
  `w`-masses `n2` in `T_{p0} Y1` and taking logarithms again);
* the cost bound `Σ β(n2)·Y' ≤ G b*² T*` at the second center (from §3, (3) and the zero of the
  horizontal projection; `Y'` the divided loss vector of the level).

`sr2CS2_level_Y` is the divided loss vector of a barycenter level.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Cone

/-- The divided loss vector `Y'` at the barycenter `p` (masses `n`) of the triple `v`. -/
noncomputable def sr2CS2_level_Y {Y : Type} [MetricSpace Y] (hY : CATZero Y) (v : Fin 3 → Y)
    (p : Y) (s t n : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  srDivLoss t n (zbD n (fun a => dist p (v a))
    ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))])
    (fun k => s k ^ 2 - ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
      dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))] k ^ 2) e

/-- The two dual exclusions of §6 for coefficients `W`, scaled masses `N` (second center) and
`w` (tilted center), and cost `T*`: route 1 `(a, b) = (N, w)` or route 2 `(a, b) = (w, N)`.
This is the real content of a passing `dual` (ModSr2CapIvADual `sr2IvA_dual_direct` /
`sr2IvA_dual_inter`). -/
def Sr2CS2Excl (W N w : Fin 3 → ℝ) (Ts : ℝ) : Prop :=
  (∀ y : Fin 3 → ℝ, (∀ c, 0 ≤ y c) → (∀ r, sr2b W N r ≤ ∑ c, sr2M W N r c * y c) →
      ∑ c, w c * y c ≤ Ts → False) ∨
  (∀ y : Fin 3 → ℝ, (∀ c, 0 ≤ y c) → (∀ r, sr2b W w r ≤ ∑ c, sr2M W w r c * y c) →
      ∑ c, N c * y c ≤ Ts → False)

theorem sr2CS2_M_scale (W N : Fin 3 → ℝ) (k : ℝ) (hk : 0 < k) (hN : ∀ i, 0 < N i) (r c : Fin 3) :
    sr2M W (fun i => N i / k) r c = sr2M W N r c := by
  unfold sr2M
  split_ifs
  · congr 1
    have := hN r
    field_simp
  · rfl
  · rfl

theorem sr2CS2_b_scale (W N : Fin 3 → ℝ) (k : ℝ) (r : Fin 3) :
    sr2b W (fun i => N i / k) r = sr2b W N r / k := by
  unfold sr2b; ring

/-- (8) for the unscaled divided loss gives (8) for the scaled one `y = Y'/(G b*)`. -/
theorem sr2CS2_rows_scaled (W N Y : Fin 3 → ℝ) (G bs : ℝ) (hG : 0 < G) (hbs : 0 < bs)
    (hN : ∀ i, 0 < N i) (h : ∀ k, G * sr2b W N k ≤ ∑ c, sr2M W N k c * Y c) (r : Fin 3) :
    sr2b W (fun i => N i / bs) r ≤
      ∑ c, sr2M W (fun i => N i / bs) r c * (Y c / (G * bs)) := by
  rw [sr2CS2_b_scale]
  simp only [sr2CS2_M_scale W N bs hbs hN]
  have e : ∑ c, sr2M W N r c * (Y c / (G * bs)) = (∑ c, sr2M W N r c * Y c) / (G * bs) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [e, div_le_div_iff₀ hbs (by positivity)]
  have := h r
  nlinarith

theorem sr2CS2_sum_scale (a y : Fin 3 → ℝ) (G bs : ℝ) :
    ∑ c, a c / bs * (y c / (G * bs)) = (∑ c, a c * y c) / (G * bs ^ 2) := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring

set_option maxHeartbeats 6400000 in
/-- **The contradiction in the radially split second cone** (cap.md §§4–6). -/
theorem sr2CS2_cone {Y1 : Type} [MetricSpace Y1] (hY1 : CATZero Y1)
    (H1 : SpectralPlacementPrices ℚ Y1) (v : Fin 3 → Y1) (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (p0 : Y1) (n : Fin 3 → ℝ) (hn0 : ∀ a, 0 < n a) (hn1 : n 0 + n 1 + n 2 = 1)
    (hmin : ∀ y : Y1, ∑ a, n a * dist p0 (v a) ^ 2 ≤ ∑ a, n a * dist y (v a) ^ 2)
    (up um : TangentCone hY1 p0)
    (hop : (TangentCone.coneData hY1 p0).Opposite up um)
    (hu1 : (TangentCone.coneData hY1 p0).normSq up = 1)
    (hw_par : ∀ a, (TangentCone.coneData hY1 p0).Parallel up um (TangentCone.log hY1 p0 (v a)))
    (z : ℝ) (hz : 0 < z)
    (hcoord : (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 0)) -
              (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = -z / 2 ∧
              (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 2)) -
              (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = z / 2)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e)
    (ht0 : ∀ a, 0 < t a) (hN0 : ∀ a, 0 < srBeta t n a)
    (hd'_le_s : dist (TangentCone.log hY1 p0 (v 1)) (TangentCone.log hY1 p0 (v 2)) ≤ s 0 ∧
                dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 2)) ≤ s 1 ∧
                dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 1)) ≤ s 2)
    (bs : ℝ) (hbs : 0 < bs) (n2 : ℝ → Fin 3 → ℝ) (Tst : ℝ → ℝ)
    (hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v p0 s t n e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 * Tst θ)
    (k : Bool) (X c U α d0 f : ℝ) (hX : X = (s 0 - s 2) / s 1)
    (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ z ^ 2) (hm : s 1 < 2 * sr2CS2_m s)
    (hc : 0 < c) (hcb : c ≤ Real.sqrt f * sr2CS2_bp k s f)
    (hU : 1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U) (hα0 : 0 ≤ α) (hα : α ≤ sr2CS2_Ip k s ^ 2 / 6)
    (hsgn : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) X c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t n i / bs) (fun i => srBeta t (n2 θ) i / bs) (Tst θ)) :
    False := by
  set hW := TangentCone.catZero hY1 p0 with hWdef
  set T2 := TangentCone.coneData hY1 p0 with hT2def
  set w : Fin 3 → TangentCone hY1 p0 := fun a => TangentCone.log hY1 p0 (v a) with hwdef
  have hG : 0 < e * t 0 * t 1 * t 2 := by have := ht0 0; have := ht0 1; have := ht0 2; positivity
  obtain ⟨H2, hH2_1, hH2_2⟩ := sr_zt_logPrices_scale H1 hY1 p0
  have hdiag2 : H2.diagonal {w 0, w 1, w 2} ≤ 1 := by
    have h := hH2_1 v; rw [zt_image_fin3, zt_image_fin3] at h; exact h.trans hdiag1
  have hscale2 : H2.diagonal {T2.scale 2 (w 0), T2.scale 2 (w 1), T2.scale 2 (w 2)} ≤ 2 := by
    have h := hH2_2 v; rw [zt_image_fin3, zt_image_fin3] at h; linarith
  obtain ⟨ζ, hζ⟩ := sr2Hemi_zeta (hW := hW) H2 hop hu1 w hw_par hscale2 hz hcoord
  have hrun : ∀ (plus : Bool),
      ((plus = true ∧ -(z / s 1 * sr2CS2_bp k s f) * d0 ≤ ζ / s 1) ∨
        (plus = false ∧ ζ / s 1 < -(z / s 1 * sr2CS2_bp k s f) * d0)) → False := by
    intro plus hsign
    obtain ⟨W, θ, hW1, hcor, hw0, hex⟩ := hsgn plus
    obtain ⟨hn20, hn21, hwy⟩ := hn2 θ hw0
    set Ts := Tst θ with hTs
    -- (7) at every contact of a chord, from a dominated triangle
    have h7F : ∀ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T2 hW H2 up um w z F →
        sr2HemiL0 F ≤ s 0 → sr2HemiL1 F ≤ s 1 → sr2HemiL2 F ≤ s 2 →
        1 ≤ (1 - W 0) * srF (s 0) e (t 0) (s 0 - sr2HemiL0 F) +
          (1 - W 1) * srF (s 1) e (t 1) (s 1 - sr2HemiL1 F) +
          (1 - W 2) * srF (s 2) e (t 2) (s 2 - sr2HemiL2 F) := by
      intro F hF hl0 hl1 hl2
      exact sr2CS2_sevenK k s t W e X c U α d0 z f ζ plus he he0 hs0 ht0 hX hz hf hfz hm hc hcb hU
        hα0 hα hsign hcor F hF.1 hF.2.1 hF.2.2.1 hl0 hl1 hl2 (hζ F hF)
    -- route 1 level: contacts in `T_{p0} Y1`
    have h7 : ∀ c : SrDiffContact hW w,
        1 ≤ (1 - W 0) * srF (s 0) e (t 0) (s 0 - sr2CS2_cl hW w c 0) +
          (1 - W 1) * srF (s 1) e (t 1) (s 1 - sr2CS2_cl hW w c 1) +
          (1 - W 2) * srF (s 2) e (t 2) (s 2 - sr2CS2_cl hW w c 2) := by
      intro c
      obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord H2 hop hu1 w hw_par hcoord c.hij c.hik c.hjk
        c.hl0 c.hl1 c.hf
      have e0 : sr2CS2_cl hW w c 0 = sr2HemiL0 F := h0.symm
      have e1 : sr2CS2_cl hW w c 1 = sr2HemiL1 F := h1.symm
      have e2 : sr2CS2_cl hW w c 2 = sr2HemiL2 F := h2.symm
      rw [e0, e1, e2]
      refine h7F F hF ?_ ?_ ?_
      · rw [h0]; exact (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.1
      · rw [h1]; exact (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.1
      · rw [h2]; exact (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.2
    obtain ⟨hY0, h8⟩ := sr2CS2_rows hY1 H1 v hdiag1 p0 n hn0 hn1 hmin s t W e he he0 hs0 hs1 ht
      ht0 hN0 hW1 hd'_le_s h7
    set Y' := sr2CS2_level_Y hY1 v p0 s t n e with hY'def
    rcases hex with r1 | r2
    · refine r1 (fun c => Y' c / ((e * t 0 * t 1 * t 2) * bs)) (fun c => div_nonneg (hY0 c)
        (by positivity)) (sr2CS2_rows_scaled W (srBeta t n) Y' _ bs hG hbs hN0 h8) ?_
      rw [sr2CS2_sum_scale, div_le_iff₀ (by positivity)]
      linarith
    · -- route 2: recentre at the `w`-masses `n2` in `T_{p0} Y1` and take logarithms again
      obtain ⟨p2, hp2min, -⟩ := sr_cat0_barycenter hW (by norm_num) w (n2 θ) hn20
      have hp2par := sr2Hemi_bary_parallel hW hop hu1 w hw_par (n2 θ) hn20 hp2min
      obtain ⟨Hp, hHp, -⟩ := sr_zt_logPrices_scale H2 hW p2
      set hW2 := TangentCone.catZero hW p2 with hW2def
      have hd2 : dist (TangentCone.log hW p2 (w 1)) (TangentCone.log hW p2 (w 2)) ≤ s 0 ∧
          dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 2)) ≤ s 1 ∧
          dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 1)) ≤ s 2 :=
        ⟨(TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.1,
         (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.1,
         (TangentCone.dist_log_le hW _ _ _).trans hd'_le_s.2.2⟩
      have h7' : ∀ c : SrDiffContact hW2 (fun a => TangentCone.log hW p2 (w a)),
          1 ≤ (1 - W 0) * srF (s 0) e (t 0)
                (s 0 - sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 0) +
            (1 - W 1) * srF (s 1) e (t 1)
                (s 1 - sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 1) +
            (1 - W 2) * srF (s 2) e (t 2)
                (s 2 - sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 2) := by
        intro c
        obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord_log H2 hop hu1 w hw_par hcoord hp2par Hp
          hHp c.hij c.hik c.hjk c.hl0 c.hl1 c.hf
        have e0 : sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 0 = sr2HemiL0 F := h0.symm
        have e1 : sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 1 = sr2HemiL1 F := h1.symm
        have e2 : sr2CS2_cl hW2 (fun a => TangentCone.log hW p2 (w a)) c 2 = sr2HemiL2 F := h2.symm
        rw [e0, e1, e2]
        refine h7F F hF ?_ ?_ ?_
        · rw [h0]; exact (TangentCone.dist_log_le hW2 _ _ _).trans hd2.1
        · rw [h1]; exact (TangentCone.dist_log_le hW2 _ _ _).trans hd2.2.1
        · rw [h2]; exact (TangentCone.dist_log_le hW2 _ _ _).trans hd2.2.2
      obtain ⟨hYb0, h8b⟩ := sr2CS2_rows hW H2 w hdiag2 p2 (n2 θ) hn20 hn21 hp2min s t W e he he0 hs0
        hs1 ht ht0 hw0 hW1 hd2 h7'
      set Yb := sr2CS2_level_Y hW w p2 s t (n2 θ) e with hYbdef
      -- (3): `β(n)·Ȳ ≤ β(n2)·Y'`
      have h3 : ∑ k, srBeta t n k * Yb k ≤ ∑ k, srBeta t (n2 θ) k * Y' k := by
        have hr' : ∀ i, dist p2 (w i) ^ 2 =
            dist p0 (v i) ^ 2 - 2 * T2.pairing p2 (w i) + T2.normSq p2 := by
          intro i
          have h := T2.dist_sq p2 (w i)
          rw [hwdef, TangentCone.normSq_log] at h
          simp only [hwdef]; linarith
        have hPn : ∑ i : Fin 3, n2 θ i * T2.pairing p2 (w i) = T2.normSq p2 := by
          have h := sr_radial_stationarity T2 w (n2 θ) (by simpa [Fin.sum_univ_three] using hn21) p2
            hp2min
          rw [← h]; exact Finset.sum_congr rfl fun i _ => by rw [T2.pairing_comm]
        have hPm : ∑ i : Fin 3, n i * T2.pairing p2 (w i) ≤ 0 :=
          zb_wpairing_cone hY1 p0 v n (fun i => (hn0 i).le) hmin p2
        have := sr_secondBary_sumK_le s t n (n2 θ) (fun a => dist p0 (v a)) (fun a => dist p2 (w a))
          ![dist (w 1) (w 2), dist (w 0) (w 2), dist (w 0) (w 1)]
          ![dist (TangentCone.log hW p2 (w 1)) (TangentCone.log hW p2 (w 2)),
            dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 2)),
            dist (TangentCone.log hW p2 (w 0)) (TangentCone.log hW p2 (w 1))]
          e (fun i => T2.pairing p2 (w i)) (T2.normSq p2) he (ht 0) (ht 1) (ht 2)
          (ht0 0).ne' (ht0 1).ne' (ht0 2).ne' hn1 hn21 hr' hPn hPm
        exact this
      refine r2 (fun c => Yb c / ((e * t 0 * t 1 * t 2) * bs)) (fun c => div_nonneg (hYb0 c)
        (by positivity)) (sr2CS2_rows_scaled W (srBeta t (n2 θ)) Yb _ bs hG hbs hw0 h8b) ?_
      rw [sr2CS2_sum_scale, div_le_iff₀ (by positivity)]
      linarith
  by_cases hcase : -(z / s 1 * sr2CS2_bp k s f) * d0 ≤ ζ / s 1
  · exact hrun true (Or.inl ⟨rfl, hcase⟩)
  · exact hrun false (Or.inr ⟨rfl, lt_of_not_ge hcase⟩)

end Sr2CS2Cone

end Modular
end APSPResearch
