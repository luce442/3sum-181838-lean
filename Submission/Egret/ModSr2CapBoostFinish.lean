/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostFinish of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapBoostZero
set_option maxHeartbeats 1800000

/-!
# Cap item 2: closing one leaf (ModSr2CapBoostFinish)

* `sr2Bst_four`: at a balancing zero, bound (4) (retaining `t = −P_m/(G b*²)`) gives `P ≠ 0`,
  `f s₁² ≤ zz²` for `zz = (P₂ − P₀)/|P|`, and the basic bound `u f/D + b₂ t ≤ a` of radial.md
  (`D = G/s₁²`, `a = ε P_{P*}/(G b*)`).
* `sr2Bst_finish`: with a credit `cr` already subtracted from `ΣK` and the leaf alternative
  `f > 1` or `Sr2BstAng … f cr`, a bound `f s₁² ≤ zz²` at `p0 ≠ o` is contradictory
  (`f > 1` against `|zz| ≤ s₁`; otherwise `sr2Bst_cone`).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstFinish

/-- At a zero (`P₀ − 2P₁ + P₂ = 0`), `P_{P*} = P₂ − P₀` and `P_{H*} = 0`. -/
theorem sr2Bst_PP_eq (s t P : Fin 3 → ℝ) (e : ℝ) (hH0' : P 0 - 2 * P 1 + P 2 = 0) :
    ∑ k, sr2CS2_P s t e k * P k = P 2 - P 0 ∧ ∑ k, sr2CS2_H t k * P k = 0 := by
  constructor
  · simp only [sr2CS2_P, sr2CS2_H, srZ, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (sr2CS2_a s t e * t 1 / 2) * hH0'
  · simp only [sr2CS2_H, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(t 1) / 2) * hH0'

set_option maxHeartbeats 8000000 in
/-- **Bound (4) at a zero**, retaining the radial term. Scalars: `P k = ⟨p0, v_k⟩`, `np = |p0|`. -/
theorem sr2Bst_four (s t m x K P : Fin 3 → ℝ) (e bs Cr Λ ε u0 lam vs np γ b2 f : ℝ)
    (he0 : 0 < e) (hs1 : 0 < s 1) (ht0 : ∀ k, 0 < t k) (hbs : 0 < bs) (hε : ε = 1 ∨ ε = -1)
    (hu : 0 < u0 + lam * vs) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ Cr) (hnp : 0 ≤ np)
    (hP0 : np = 0 → ∀ k, P k = 0)
    (hPm : ∑ k, m k * P k ≤ 0)
    (hnsq : np ^ 2 = ∑ k, m k * P k + bs * (ε * (u0 + lam * vs) * ∑ k, sr2CS2_P s t e k * P k))
    (hH0' : P 0 - 2 * P 1 + P 2 = 0)
    (hPP : ε * (∑ k, sr2CS2_P s t e k * P k) / (sr2CS2_G t e * bs) =
        (u0 + lam * vs) * sr2CS2_R s t e - (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_pv s t m e bs ε) K))
    (hzero : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) K =
        sr2CS2_h s t e * vs)
    (hK0 : ∀ k, 0 ≤ K k)
    (hKs : K 0 + K 1 + K 2 = Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) +
        (∑ k, m k * P k) / (sr2CS2_G t e * bs ^ 2))
    (hb2 : 0 ≤ b2) (hb2i : ∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2)
    (hf0 : 0 < f)
    (hfdef : f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * vs) / (u0 + lam * vs))) :
    0 < np ∧ f * s 1 ^ 2 ≤ ((P 2 - P 0) / np) ^ 2 ∧
      (u0 + lam * vs) * f / (sr2CS2_G t e / s 1 ^ 2) +
        b2 * (-(∑ k, m k * P k) / (sr2CS2_G t e * bs ^ 2)) ≤
      ε * (∑ k, sr2CS2_P s t e k * P k) / (sr2CS2_G t e * bs) := by
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  set u := u0 + lam * vs with hud
  set Pm := ∑ k, m k * P k with hPmd
  set PP := ∑ k, sr2CS2_P s t e k * P k with hPPd
  set tt := -Pm / (G * bs ^ 2) with httd
  have htt0 : 0 ≤ tt := div_nonneg (by linarith) (by positivity)
  set Fv := Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
      b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
      γ * sr2CS2_h s t e * vs with hFv
  have hKs' : K 0 + K 1 + K 2 ≤ Λ * ((x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
      vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) - tt := by
    rw [hKs, httd, neg_div]; linarith
  have hQ := sr2Bst_bound4Q (sr2CS2_pv s t m e bs ε) (sr2CS2_hv t m bs) x K u
    (sr2CS2_R s t e) (sr2CS2_h s t e) vs γ b2 Λ Cr _ _ (ε * PP / (G * bs)) tt hK0 hKs' hΛ0 hΛC
    hb2 hb2i hzero hPP
  -- `f/D ≤ R − F/u`
  have hfD : u * f / (G / s 1 ^ 2) ≤ u * sr2CS2_R s t e - Fv := by
    have h1 : f / (G / s 1 ^ 2) ≤ sr2CS2_R s t e - Fv / u := by
      rw [div_le_iff₀ (by positivity)]
      have : G / s 1 ^ 2 * (sr2CS2_R s t e - Fv / u) = G * (sr2CS2_R s t e - Fv / u) / s 1 ^ 2 := by
        ring
      rw [mul_comm, this, le_div_iff₀ (by positivity)]; linarith
    have h2 : u * (sr2CS2_R s t e - Fv / u) = u * sr2CS2_R s t e - Fv := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hu.le
    rw [h2] at h3
    calc u * f / (G / s 1 ^ 2) = u * (f / (G / s 1 ^ 2)) := by ring
      _ ≤ _ := h3
  have hRF : 0 < u * sr2CS2_R s t e - Fv := by
    have : 0 < u * f / (G / s 1 ^ 2) := by positivity
    linarith
  have hbt : 0 ≤ b2 * tt := mul_nonneg hb2 htt0
  have hbasic : u * f / (G / s 1 ^ 2) + b2 * tt ≤ ε * PP / (G * bs) := by linarith
  have hnp0 : 0 < np := by
    rcases lt_or_eq_of_le hnp with h | h
    · exact h
    · exfalso
      have hP := hP0 h.symm
      have : PP = 0 := by simp [hPPd, hP]
      rw [this, mul_zero, zero_div] at hQ
      linarith
  have hP : np ^ 2 ≤ bs * (ε * u * PP) := by
    have : bs * (ε * u * PP) = bs * (ε * u * PP) := rfl
    have h := hnsq
    nlinarith [hPm]
  have hfb := sr2Bound4_z (pp := PP) (Pn2 := np ^ 2) (R := sr2CS2_R s t e) (F := Fv) (by positivity)
    hbs hu hG hs1 hε hP (by linarith)
    (by
      have : G / s 1 ^ 2 * (sr2CS2_R s t e - Fv / u) = G * (sr2CS2_R s t e - Fv / u) / s 1 ^ 2 := by
        ring
      rw [this, le_div_iff₀ (by positivity)]; linarith)
    hf0
  have hP_eq : PP = P 2 - P 0 := (sr2Bst_PP_eq s t P e hH0').1
  refine ⟨hnp0, ?_, hbasic⟩
  rw [← hP_eq, div_pow, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hfb
  linarith

set_option maxHeartbeats 16000000 in
/-- **Closing a leaf**: `f > 1` or the angular/dual test (cost `T* − cr`) at a zero with
`ΣK ≤ Λ(A + vZ*) − cr` and `f s₁² ≤ zz²`. -/
theorem sr2Bst_finish {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (H1 : SpectralPlacementPrices ℚ (TangentCone hX O)) (v : Fin 3 → TangentCone hX O)
    (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1) (ht : ∀ k, t k = 2 * s k - e)
    (ht0 : ∀ k, 0 < t k)
    (hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2)
    (m : Fin 3 → ℝ) (hm1 : m 0 + m 1 + m 2 = 1) (hB0 : ∀ k, 0 < srBeta t m k)
    (bs Cr Λ : ℝ) (hbs : 0 < bs) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ Cr)
    (hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0)
    (x : Fin 3 → ℝ) (ε u0 lam vs : ℝ)
    (hN : ∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam vs i)
    (p0 : TangentCone hX O)
    (hn0 : ∀ k, 0 < sr2Bst_n s t m e bs ε u0 lam vs k)
    (hn1 : sr2Bst_n s t m e bs ε u0 lam vs 0 + sr2Bst_n s t m e bs ε u0 lam vs 1 +
        sr2Bst_n s t m e bs ε u0 lam vs 2 = 1)
    (hmin : ∀ y : TangentCone hX O, ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist p0 (v k) ^ 2 ≤
        ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist y (v k) ^ 2)
    (hH0' : (TangentCone.coneData hX O).pairing p0 (v 0) -
        2 * (TangentCone.coneData hX O).pairing p0 (v 1) +
        (TangentCone.coneData hX O).pairing p0 (v 2) = 0)
    (hzero : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_hv t m bs) (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs) =
        sr2CS2_h s t e * vs)
    (cr : ℝ)
    (hKs : sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 0 +
        sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 1 +
        sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 2 ≤
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) - cr)
    (hnp0 : 0 < dist (TangentCone.coneData hX O).vertex p0)
    (f : ℝ) (hfz : f * s 1 ^ 2 ≤ (((TangentCone.coneData hX O).pairing p0 (v 2) -
        (TangentCone.coneData hX O).pairing p0 (v 0)) /
          dist (TangentCone.coneData hX O).vertex p0) ^ 2)
    (hleaf : 1 < f ∨ Sr2BstAng s t m x e bs Cr ε u0 lam vs f cr) : False := by
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O with hT1def
  set zz := (T1.pairing p0 (v 2) - T1.pairing p0 (v 0)) / dist T1.vertex p0 with hzzdef
  set n := sr2Bst_n s t m e bs ε u0 lam vs with hndef
  set K := sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs with hKdef
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  have hzabs : |zz| ≤ s 1 := (sr2Bst_zabs T1 p0 (v 0) (v 2) hnp0).trans hd_le_s.2.1
  have hzsq : zz ^ 2 ≤ s 1 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzabs 2
  have hs1p := hs0 1
  rcases hleaf with h1f | hang
  · have : 1 * s 1 ^ 2 < f * s 1 ^ 2 := mul_lt_mul_of_pos_right h1f (by positivity)
    linarith
  obtain ⟨k, c, U, α, d0, hf, hm, hc, hcb, hU, hα0, hα, hsgn⟩ := hang
  have hf0 : 0 < f := by
    rcases lt_or_eq_of_le hf with h | h
    · exact h
    · exfalso; rw [← h, Real.sqrt_zero, zero_mul] at hcb; linarith
  have hz0 : zz ≠ 0 := by
    intro h0; rw [h0] at hfz
    have : 0 < f * s 1 ^ 2 := by positivity
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  have hβn : ∀ k, srBeta t n k = bs * sr2CS2_N s t m e bs ε u0 lam vs k :=
    fun k => sr2Bst_beta_n s t m e bs ε u0 lam vs hbs ht0 k
  have hNb : ∀ k, 0 < srBeta t n k := fun k => by rw [hβn]; exact mul_pos hbs (hN k)
  let n2 : ℝ → Fin 3 → ℝ := fun θ k => m k + bs * θ * sr2CS2_H t k
  have hβn2 : ∀ θ k, srBeta t (n2 θ) k =
      bs * (sr2CS2_B t m bs k + θ * srBeta t (sr2CS2_H t) k) := by
    intro θ k
    have := hbs.ne'; have := (ht0 0).ne'; have := (ht0 1).ne'; have := (ht0 2).ne'
    simp only [sr2CS2_B, srBeta, n2]; field_simp; ring
  let Tst : ℝ → ℝ := fun θ => sr2Bst_Tst s t m x e bs Cr ε u0 lam vs θ - cr
  have hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v p0 s t n e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 * Tst θ := by
    intro θ hβ
    refine ⟨sr2CS2_pos_of_beta t _ ht0 hβ, by
      simp only [n2]; linear_combination hm1 + bs * θ * hHs_sum, ?_⟩
    have hGe : e * t 0 * t 1 * t 2 = G := rfl
    rw [hGe]
    have hid : ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v p0 s t n e k =
        G * bs ^ 2 * (K 0 + K 1 + K 2 + θ * sr2Dot (sr2CS2_hv t m bs) K) := by
      have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
      have := hG.ne'
      simp only [hβn2, hKdef, sr2Bst_Kc, sr2Dot, sr2CS2_hv, sr2CS2_B, Fin.sum_univ_three, ← hGdef,
        ← hndef]
      field_simp; ring
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_ hGb.le
    have hz' : sr2Dot (sr2CS2_hv t m bs) K =
        Λ * sr2Dot (sr2CS2_hv t m bs) x - sr2CS2_h s t e * vs := by
      have : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) = Λ * sr2Dot (sr2CS2_hv t m bs) x := by
        simp only [sr2Dot]; ring
      linarith
    rw [hz']
    have hmx := sr2CS2_mul_le_max (y := x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
            vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
            θ * sr2Dot (sr2CS2_hv t m bs) x) hΛ0 hΛC
    simp only [Tst, sr2Bst_Tst, sr2Bst_AZ]
    linarith
  have hsgn' : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t n i / bs) (fun i => srBeta t (n2 θ) i / bs) (Tst θ) := by
    intro plus
    obtain ⟨W, θ, hW1, hcor, hpos, hex⟩ := hsgn plus
    refine ⟨W, θ, hW1, hcor, fun k => by rw [hβn2]; exact mul_pos hbs (hpos k), ?_⟩
    have e1 : (fun i => srBeta t n i / bs) = sr2CS2_N s t m e bs ε u0 lam vs :=
      funext fun i => by rw [hβn]; field_simp
    have e2 : (fun i => srBeta t (n2 θ) i / bs) =
        fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a :=
      funext fun i => by rw [hβn2]; field_simp
    rw [e1, e2]; exact hex
  exact sr2Bst_cone hX O H1 v hdiag1 p0 n hn0 hn1 hmin hnp0 hH0' zz rfl hz0 s t e he he0 hs0 hs1
    ht ht0 hNb hd_le_s bs hbs n2 Tst hn2 k c U α d0 f hf hfz hm hc hcb hU hα0 hα hsgn'

end Sr2BstFinish

end Modular
end APSPResearch
