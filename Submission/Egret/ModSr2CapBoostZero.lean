/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostZero of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapBoostLemmas
set_option maxHeartbeats 1800000

/-!
# Cap item 2: the balancing zero of one path (ModSr2CapBoostZero)

Reference: `cap.md` §3, `radial.md` (the equality preceding (3)).

`sr2Bst_zero` is the middle part of `sr2CS2_point` as a standalone lemma: in the first tangent
cone `T_O X` (sites `v`, first masses `m`, loss direction `x` with `Λx = L`), a path frame
(sign `ε`, `u(v) = u₀ + λv`, vertex tests at `v₋ ≤ 0 ≤ v₊`, `u > 0` and `N > 0` on `[v₋, v₊]`)
has a zero `vs` of the perpendicular projection. At the barycenter `p0` of the masses
`n = m + b*(ε u(vs) P* + vs H*)` it returns the identities used afterwards, with the radial
term **retained**: `ΣK = Λ(A + vs Z*) + P_m/(G b*²)` (not only `≤`).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstZero

/-- The second-center masses `n(w) = m + b*(ε u(w) P* + w H*)`. -/
noncomputable def sr2Bst_n (s t m : Fin 3 → ℝ) (e bs ε u0 lam w : ℝ) : Fin 3 → ℝ :=
  fun k => m k + bs * (ε * (u0 + lam * w) * sr2CS2_P s t e k + w * sr2CS2_H t k)

/-- The scaled second loss vector `K_k = β_k(m) Y'_k/(G b*²)` at the barycenter `p0`. -/
noncomputable def sr2Bst_Kc {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (v : Fin 3 → TangentCone hX O) (p0 : TangentCone hX O) (s t m : Fin 3 → ℝ)
    (e bs ε u0 lam w : ℝ) : Fin 3 → ℝ :=
  fun k => srBeta t m k *
    sr2CS2_level_Y (TangentCone.catZero hX O) v p0 s t (sr2Bst_n s t m e bs ε u0 lam w) e k /
      (sr2CS2_G t e * bs ^ 2)

/-- The first divided loss vector `Y` at the first center. -/
noncomputable def sr2Bst_Y1 {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (v : Fin 3 → TangentCone hX O) (s t m r : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  srDivLoss t m (zbD m r ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)])
    (fun k => s k ^ 2 - ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)] k ^ 2) e

theorem sr2Bst_beta_n (s t m : Fin 3 → ℝ) (e bs ε u0 lam w : ℝ) (hbs : 0 < bs)
    (ht0 : ∀ k, 0 < t k) (k : Fin 3) :
    srBeta t (sr2Bst_n s t m e bs ε u0 lam w) k = bs * sr2CS2_N s t m e bs ε u0 lam w k := by
  have := hbs.ne'; have := (ht0 0).ne'; have := (ht0 1).ne'; have := (ht0 2).ne'
  simp only [sr2CS2_N, sr2CS2_B, srBeta, sr2Bst_n]; field_simp; ring

set_option maxHeartbeats 32000000 in
/-- **The balancing zero of a path** (cap.md §3) with the identities at it. -/
theorem sr2Bst_zero {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (H1 : SpectralPlacementPrices ℚ (TangentCone hX O)) (v : Fin 3 → TangentCone hX O)
    (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1) (ht : ∀ k, t k = 2 * s k - e)
    (ht0 : ∀ k, 0 < t k)
    (r : Fin 3 → ℝ) (hr : ∀ k, (TangentCone.coneData hX O).normSq (v k) = r k ^ 2)
    (hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2)
    (m : Fin 3 → ℝ) (hm1 : m 0 + m 1 + m 2 = 1) (hB0 : ∀ k, 0 < srBeta t m k)
    (hPm : ∀ p : TangentCone hX O, ∑ k, m k * (TangentCone.coneData hX O).pairing p (v k) ≤ 0)
    (bs Cr Λ : ℝ) (hbs : 0 < bs) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ Cr) (hh0 : 0 < sr2CS2_h s t e)
    (hUHP : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) = 0)
    (hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0)
    (hPs_sum : sr2CS2_P s t e 0 + sr2CS2_P s t e 1 + sr2CS2_P s t e 2 = 0)
    (x : Fin 3 → ℝ)
    (hxL : ∀ i, Λ * x i = srBeta t m i * sr2Bst_Y1 hX O v s t m r e i / (sr2CS2_G t e * bs ^ 2))
    (ε u0 lam vlo vhi M rr : ℝ) (hε : ε = 1 ∨ ε = -1) (hvlo : vlo ≤ 0) (hvhi : 0 ≤ vhi)
    (hM0 : 0 ≤ M) (hrr0 : 0 ≤ rr)
    (hM : ∀ i, sr2CS2_hv t m bs i ≤ M) (hrr : ∀ i, -sr2CS2_hv t m bs i ≤ rr)
    (htlo : sr2CS2_h s t e * vlo + Cr * (-sr2Dot (sr2CS2_hv t m bs) x +
      M * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vlo * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ≤ 0)
    (hthi : 0 ≤ sr2CS2_h s t e * vhi - Cr * (sr2Dot (sr2CS2_hv t m bs) x +
      rr * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))))
    (hIcc : ∀ w ∈ Icc vlo vhi, 0 < u0 + lam * w ∧
      ∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam w i) :
    ∃ vs ∈ Icc vlo vhi, ∃ p0 : TangentCone hX O,
      (∀ k, 0 < sr2Bst_n s t m e bs ε u0 lam vs k) ∧
      sr2Bst_n s t m e bs ε u0 lam vs 0 + sr2Bst_n s t m e bs ε u0 lam vs 1 +
        sr2Bst_n s t m e bs ε u0 lam vs 2 = 1 ∧
      (∀ y : TangentCone hX O, ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist p0 (v k) ^ 2 ≤
        ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist y (v k) ^ 2) ∧
      (TangentCone.coneData hX O).pairing p0 (v 0) -
        2 * (TangentCone.coneData hX O).pairing p0 (v 1) +
        (TangentCone.coneData hX O).pairing p0 (v 2) = 0 ∧
      dist (TangentCone.coneData hX O).vertex p0 ^ 2 =
        ∑ k, m k * (TangentCone.coneData hX O).pairing p0 (v k) +
        bs * (ε * (u0 + lam * vs) *
          ∑ k, sr2CS2_P s t e k * (TangentCone.coneData hX O).pairing p0 (v k)) ∧
      ε * (∑ k, sr2CS2_P s t e k * (TangentCone.coneData hX O).pairing p0 (v k)) /
          (sr2CS2_G t e * bs) =
        (u0 + lam * vs) * sr2CS2_R s t e - (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_pv s t m e bs ε) (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs)) ∧
      sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_hv t m bs) (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs) =
        sr2CS2_h s t e * vs ∧
      (∀ k, 0 ≤ sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs k) ∧
      sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 0 + sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 1 +
        sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 2 =
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) +
        (∑ k, m k * (TangentCone.coneData hX O).pairing p0 (v k)) /
          (sr2CS2_G t e * bs ^ 2) := by
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O with hT1def
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  set d : Fin 3 → ℝ := ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)] with hddef
  obtain ⟨Y1, hY1eq⟩ : ∃ Y1 : Fin 3 → ℝ,
      Y1 = fun k => srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := ⟨_, rfl⟩
  have hxL' : ∀ i, Λ * x i = srBeta t m i * Y1 i / (G * bs ^ 2) := fun i => by
    rw [hxL i, hY1eq]; rfl
  clear hxL
  let n_fam : ℝ → Fin 3 → ℝ := fun val => sr2Bst_n s t m e bs ε u0 lam val
  have hn_sum : ∀ val, n_fam val 0 + n_fam val 1 + n_fam val 2 = 1 := fun val => by
    simp only [n_fam, sr2Bst_n]
    linear_combination hm1 + bs * ε * (u0 + lam * val) * hPs_sum + bs * val * hHs_sum
  have hβn : ∀ val k, srBeta t (n_fam val) k = bs * sr2CS2_N s t m e bs ε u0 lam val k :=
    fun val k => sr2Bst_beta_n s t m e bs ε u0 lam val hbs ht0 k
  have hNb : ∀ val ∈ Icc vlo vhi, ∀ k, 0 < srBeta t (n_fam val) k := fun val hv k => by
    rw [hβn]; exact mul_pos hbs ((hIcc val hv).2 k)
  have hn_pos : ∀ val ∈ Icc vlo vhi, ∀ k, 0 < n_fam val k := fun val hv =>
    sr2CS2_pos_of_beta t _ ht0 (hNb val hv)
  let p0_fam : ℝ → TangentCone hX O := fun val =>
    if hv : val ∈ Icc vlo vhi then
      (sr_cat0_barycenter hY1 (by norm_num) v (n_fam val) (hn_pos val hv)).choose
    else T1.vertex
  have hp0_min : ∀ val ∈ Icc vlo vhi, ∀ y : TangentCone hX O,
      ∑ k, n_fam val k * dist (p0_fam val) (v k) ^ 2 ≤ ∑ k, n_fam val k * dist y (v k) ^ 2 := by
    intro val hv y
    simp only [p0_fam, dite_cond_eq_true (eq_true hv)]
    exact (sr_cat0_barycenter hY1 (by norm_num) v (n_fam val) (hn_pos val hv)).choose_spec.1 y
  have hp0_cont : ContinuousOn p0_fam (Icc vlo vhi) :=
    sr_barycenter_continuousOn hY1 v n_fam p0_fam (Icc vlo vhi)
      (fun k => by simp only [n_fam, sr2Bst_n]; fun_prop)
      (fun val hv k => (hn_pos val hv k).le)
      (fun val _ => by simpa [Fin.sum_univ_three] using hn_sum val) hp0_min
  let P_vec : ℝ → Fin 3 → ℝ := fun val k => T1.pairing (p0_fam val) (v k)
  let PH : ℝ → ℝ := fun val => ∑ k, sr2CS2_H t k * P_vec val k
  let PP : ℝ → ℝ := fun val => ∑ k, sr2CS2_P s t e k * P_vec val k
  let Pm : ℝ → ℝ := fun val => ∑ k, m k * P_vec val k
  let nsq : ℝ → ℝ := fun val => T1.normSq (p0_fam val)
  let d'_fam : ℝ → Fin 3 → ℝ := fun val =>
    ![dist (TangentCone.log hY1 (p0_fam val) (v 1)) (TangentCone.log hY1 (p0_fam val) (v 2)),
      dist (TangentCone.log hY1 (p0_fam val) (v 0)) (TangentCone.log hY1 (p0_fam val) (v 2)),
      dist (TangentCone.log hY1 (p0_fam val) (v 0)) (TangentCone.log hY1 (p0_fam val) (v 1))]
  let Y2 : ℝ → Fin 3 → ℝ := fun val => sr2CS2_level_Y hY1 v (p0_fam val) s t (n_fam val) e
  let Kc : ℝ → Fin 3 → ℝ := fun val k => srBeta t m k * Y2 val k / (G * bs ^ 2)
  have hPH_cont : ContinuousOn PH (Icc vlo vhi) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
    unfold P_vec ConeData.pairing ConeData.normSq
    exact ((((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hp0_cont)).pow 2).add
      continuousOn_const).sub ((continuous_dist.comp_continuousOn
        (hp0_cont.prodMk continuousOn_const)).pow 2)).div_const 2
  have hhr' : ∀ val k, dist (p0_fam val) (v k) ^ 2 = r k ^ 2 - 2 * P_vec val k + nsq val :=
    fun val k => by
      have h := T1.dist_sq (p0_fam val) (v k)
      have hn : T1.normSq (v k) = r k ^ 2 := hr k
      rw [hn] at h; dsimp only [P_vec, nsq]; linarith
  have hPn_eq : ∀ val ∈ Icc vlo vhi, nsq val =
      Pm val + bs * (ε * (u0 + lam * val) * PP val + val * PH val) := fun val hv => by
    have hrad := sr_radial_stationarity T1 v (n_fam val)
      (by simpa [Fin.sum_univ_three] using hn_sum val) (p0_fam val) (hp0_min val hv)
    have hcomm : ∑ k, n_fam val k * T1.pairing (v k) (p0_fam val) =
        ∑ k, n_fam val k * P_vec val k :=
      Finset.sum_congr rfl fun k _ => by rw [T1.pairing_comm]
    have hsplit : ∑ k, n_fam val k * P_vec val k =
        Pm val + bs * (ε * (u0 + lam * val) * PP val + val * PH val) := by
      simp only [n_fam, sr2Bst_n, Pm, PP, PH, Fin.sum_univ_three]; ring
    linarith
  have hY2nn : ∀ val ∈ Icc vlo vhi, ∀ k, 0 ≤ Y2 val k := fun val hv k => by
    have hnn := sr_barycenter_divLoss_nonneg hY1 H1 v hdiag1 (p0_fam val) (n_fam val)
      (hn_pos val hv) (hn_sum val) (hp0_min val hv) s t e he he0 hs0 hs1 ht ht0
      (hNb val hv) ⟨(TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.1,
        (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.1,
        (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.2⟩
    exact hnn.2.2 k
  have hKc0 : ∀ val ∈ Icc vlo vhi, ∀ k, 0 ≤ Kc val k := fun val hv k =>
    div_nonneg (mul_nonneg (hB0 k).le (hY2nn val hv k)) hGb.le
  have hKeq : ∀ val ∈ Icc vlo vhi,
      ∑ k, srBeta t m k * Y2 val k = ∑ k, srBeta t (n_fam val) k * Y1 k + Pm val := by
    intro val hv
    have hPn_v : ∑ k, n_fam val k * P_vec val k = nsq val := by
      have := hPn_eq val hv
      simp only [n_fam, sr2Bst_n, Pm, PP, PH, Fin.sum_univ_three] at this ⊢; linarith
    have := sr_secondBary_sumK_eq s t m (n_fam val) r (fun a => dist (p0_fam val) (v a)) d
      (d'_fam val) e (P_vec val) (nsq val) he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne'
      (ht0 2).ne' hm1 (hn_sum val) (hhr' val) hPn_v
    have h2 : ∑ k, srBeta t m k * Y2 val k - ∑ k, srBeta t (n_fam val) k * Y1 k = Pm val := by
      rw [hY1eq]; exact this
    linarith
  have hKcs : ∀ val ∈ Icc vlo vhi, Kc val 0 + Kc val 1 + Kc val 2 =
      Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) +
        Pm val / (G * bs ^ 2) := by
    intro val hv
    have hL : ∑ k, srBeta t m k * Y2 val k / (G * bs ^ 2) = Kc val 0 + Kc val 1 + Kc val 2 := by
      rw [Fin.sum_univ_three]
    have hR : (∑ k, srBeta t (n_fam val) k * Y1 k) / (G * bs ^ 2) =
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) := by
      have e1 : Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) =
          ∑ k, (1 + (u0 + lam * val) * sr2CS2_pv s t m e bs ε k + val * sr2CS2_hv t m bs k) *
            (Λ * x k) := by
        simp only [sr2Dot, Fin.sum_univ_three]; ring
      rw [e1]; simp only [hxL', Finset.sum_div, hβn]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (hB0 k).ne'; have := hbs.ne'; have := hG.ne'
      simp only [sr2CS2_N, sr2CS2_pv, sr2CS2_hv, sr2CS2_B]; field_simp
    rw [← hL, ← hR, ← Finset.sum_div, hKeq val hv, add_div]
  -- identities for `P_{H*}` and `P_{P*}`
  have hPq : ∀ val (q : Fin 3 → ℝ), q 0 + q 1 + q 2 = 0 →
      ∑ k, q k * P_vec val k = bs * (ε * (u0 + lam * val) * srUForm s t e q (sr2CS2_P s t e) +
        val * srUForm s t e q (sr2CS2_H t)) - ∑ k, srBeta t q k * (Y1 k - Y2 val k) := by
    intro val q hq
    have hpq := sr_secondBary_Pq s t m (n_fam val) r (fun a => dist (p0_fam val) (v a)) d
      (d'_fam val) q e (P_vec val) (nsq val) he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne'
      (ht0 2).ne' hm1 (hn_sum val) hq (hhr' val)
    have hδ : srUForm s t e q (fun i => n_fam val i - m i) =
        bs * (ε * (u0 + lam * val) * srUForm s t e q (sr2CS2_P s t e) +
          val * srUForm s t e q (sr2CS2_H t)) := by
      simp only [srUForm, n_fam, sr2Bst_n, Fin.sum_univ_three]; ring
    rw [hY1eq, ← hδ]; exact hpq
  have hUPH : srUForm s t e (sr2CS2_P s t e) (sr2CS2_H t) = 0 := by
    rw [srUForm_symm]; exact hUHP
  have hPH : ∀ val, PH val / (G * bs) = sr2CS2_h s t e * val -
      (sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) (Kc val)) := by
    intro val
    have h1 := hPq val (sr2CS2_H t) hHs_sum
    simp only [PH] at h1 ⊢
    rw [h1, hUHP]
    have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
    have := hG.ne'
    simp only [sr2Dot, hxL', Kc, sr2CS2_hv, sr2CS2_B, sr2CS2_h, Fin.sum_univ_three, ← hGdef]
    field_simp; ring
  have hPP : ∀ val, ε * PP val / (G * bs) = (u0 + lam * val) * sr2CS2_R s t e -
      (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
        sr2Dot (sr2CS2_pv s t m e bs ε) (Kc val)) := by
    intro val
    have h1 := hPq val (sr2CS2_P s t e) hPs_sum
    simp only [PP] at h1 ⊢
    rw [h1, hUPH]
    have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
    have := hG.ne'
    simp only [sr2Dot, hxL', Kc, sr2CS2_pv, sr2CS2_B, sr2CS2_R, Fin.sum_univ_three, ← hGdef]
    rcases hε with rfl | rfl <;> (field_simp; ring)
  -- the zero
  have hKs_le : ∀ val ∈ Icc vlo vhi, Kc val 0 + Kc val 1 + Kc val 2 ≤
      Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) := by
    intro val hv
    rw [hKcs val hv]
    have : Pm val / (G * bs ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hPm _) hGb.le
    linarith
  have hφc : ContinuousOn (fun val => sr2CS2_h s t e * val -
      (sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) (Kc val)))
      (Icc vlo vhi) :=
    (hPH_cont.div_const (G * bs)).congr fun val _ => (hPH val).symm
  obtain ⟨vs, hvs, hφ0⟩ := sr2Perp_zero (by linarith) hφc
    (sr2Perp_minus _ x _ _ vlo Λ Cr M _ _ hh0.le hvlo (hKc0 vlo ⟨le_rfl, by linarith⟩)
      (hKs_le vlo ⟨le_rfl, by linarith⟩) hM0 hM hΛ0 hΛC htlo)
    (sr2Perp_plus _ x _ _ vhi Λ Cr rr _ _ hh0.le hvhi (hKc0 vhi ⟨by linarith, le_rfl⟩)
      (hKs_le vhi ⟨by linarith, le_rfl⟩) hrr0 hrr hΛ0 hΛC hthi)
  have hPH0 : PH vs = 0 := by
    have h := hPH vs; rw [hφ0] at h
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h (by positivity)
  have hH0' : P_vec vs 0 - 2 * P_vec vs 1 + P_vec vs 2 = 0 := by
    have h := hPH0
    simp only [PH, sr2CS2_H, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    have ht1 := (ht0 1).ne'
    have : t 1 * (P_vec vs 0 - 2 * P_vec vs 1 + P_vec vs 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ht1
    · exact h'
  have hKfun : sr2Bst_Kc hX O v (p0_fam vs) s t m e bs ε u0 lam vs = Kc vs := rfl
  refine ⟨vs, hvs, p0_fam vs, hn_pos vs hvs, hn_sum vs, hp0_min vs hvs, hH0', ?_, ?_, ?_,
    ?_, ?_⟩
  · have h := hPn_eq vs hvs
    rw [hPH0, mul_zero, add_zero] at h
    exact h
  · rw [hKfun]; exact hPP vs
  · rw [hKfun]; have h := hPH vs; rw [hφ0] at h; linarith
  · rw [hKfun]; exact hKc0 vs hvs
  · rw [hKfun]; exact hKcs vs hvs

end Sr2BstZero

end Modular
end APSPResearch
