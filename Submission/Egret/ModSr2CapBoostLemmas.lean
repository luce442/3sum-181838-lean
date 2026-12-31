/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostLemmas of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapBoostDefs
import Submission.Egret.ModSr2Radial
set_option maxHeartbeats 1800000

/-!
# Cap item 2: boosted groups, generic lemmas (ModSr2CapBoostLemmas)

* `sr2Bst_pair_lip`: in a Euclidean cone, `x ↦ ⟨c, x⟩` is `1`-Lipschitz for a unit `c`
  (Busemann argument along the ray of `c`, with an explicit ray parameter).
* `sr2Bst_zabs`: at a second barycenter `p0 ≠ o`, `|⟨p0, v₂⟩ − ⟨p0, v₀⟩| ≤ |p0| · d(v₀, v₂)`;
  so the horizontal coordinate `z` of cap.md §3 is at most `s₁` (in units of `s₁`, `z ≤ 1`).
* `sr2Bst_bound4Q`: `sr2Bound4_Q` retaining the radial term `t` (radial.md, "the calculation of
  (4), retaining `t`").
* `sr2Bst_cone`: the radial split at `p0` and both signs of `z`, ending in `sr2CS2_cone`
  (the cone part of `sr2CS2_point`, as a standalone lemma).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstLemmas

/-- **Unit pairings are `1`-Lipschitz** in a Euclidean cone. -/
theorem sr2Bst_pair_lip {Y : Type*} [MetricSpace Y] (T : ConeData Y) (c x y : Y)
    (hc : T.normSq c = 1) : T.pairing c x - T.pairing c y ≤ dist x y := by
  by_contra hcon
  push Not at hcon
  set δ := T.pairing c x - T.pairing c y - dist x y with hδ
  have hδ0 : 0 < δ := by linarith
  set a := dist T.vertex x
  set b := dist T.vertex y
  set d := dist x y
  have ha0 : 0 ≤ a := dist_nonneg
  have hd0 : 0 ≤ d := dist_nonneg
  set lam := (a ^ 2 + 2 * d * a + d ^ 2 + 1) / (2 * δ) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlamδ : 2 * lam * δ = a ^ 2 + 2 * d * a + d ^ 2 + 1 := by
    rw [hlam]; field_simp
  -- distances from the ray point `λc`
  have hD : ∀ w : Y, dist (T.scale lam c) w ^ 2 =
      lam ^ 2 + dist T.vertex w ^ 2 - 2 * lam * T.pairing c w := by
    intro w
    have h := T.dist_sq (T.scale lam c) w
    rw [T.normSq_scale hlam0, hc, T.pairing_scale_left hlam0] at h
    rw [h]; unfold ConeData.normSq; ring
  have hDx := hD x
  have hDy := hD y
  have hvx : dist (T.scale lam c) x ≤ lam + a := by
    have h1 := dist_triangle (T.scale lam c) T.vertex x
    have h2 : dist (T.scale lam c) T.vertex = lam := by
      have h := T.normSq_scale hlam0 c
      rw [hc, mul_one] at h
      unfold ConeData.normSq at h
      rw [dist_comm]
      exact (pow_left_inj₀ dist_nonneg hlam0 (by norm_num : (2 : ℕ) ≠ 0)).mp h
    linarith
  have htri : dist (T.scale lam c) y ≤ dist (T.scale lam c) x + d := dist_triangle _ _ _
  have hsq : dist (T.scale lam c) y ^ 2 ≤ (dist (T.scale lam c) x + d) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri 2
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hm : d * dist (T.scale lam c) x ≤ d * (lam + a) := mul_le_mul_of_nonneg_left hvx hd0
  nlinarith

/-- **`|z| ≤ s₁`**: the horizontal coordinate at a barycenter `p0 ≠ o`. -/
theorem sr2Bst_zabs {Y : Type*} [MetricSpace Y] (T : ConeData Y) (p0 w0 w2 : Y)
    (hnp0 : 0 < dist T.vertex p0) :
    |(T.pairing p0 w2 - T.pairing p0 w0) / dist T.vertex p0| ≤ dist w0 w2 := by
  set np := dist T.vertex p0
  have hk : (0 : ℝ) ≤ 1 / np := by positivity
  set Q := T.scale (1 / np) p0
  have hQ : T.normSq Q = 1 := by
    rw [T.normSq_scale hk]; show (1 / np) ^ 2 * np ^ 2 = 1; field_simp
  have hQw : ∀ w, T.pairing Q w = T.pairing p0 w / np := fun w => by
    rw [T.pairing_scale_left hk]; ring
  have e : (T.pairing p0 w2 - T.pairing p0 w0) / np = T.pairing Q w2 - T.pairing Q w0 := by
    rw [hQw, hQw]; ring
  rw [e, abs_le]
  constructor
  · have := sr2Bst_pair_lip T Q w0 w2 hQ; linarith
  · have := sr2Bst_pair_lip T Q w2 w0 hQ; rw [dist_comm] at this; linarith

/-- **Bound (4), first half, retaining `t`**: with `∑K ≤ Λ(A + vZ*) − t`, the lower bound of
`sr2Bound4_Q` improves by `b₂ t`. -/
theorem sr2Bst_bound4Q (p hvec x K : Fin 3 → ℝ) (u R h v γ b2 Λ C A Z Q tt : ℝ)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z) - tt) (hΛ0 : 0 ≤ Λ)
    (hΛC : Λ ≤ C) (hb2 : 0 ≤ b2) (hb2i : ∀ i, γ * hvec i - p i ≤ b2)
    (hzero : sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K = h * v)
    (hQ : Q = u * R - (sr2Dot p (fun i => Λ * x i) - sr2Dot p K)) :
    u * R - (C * max 0 (sr2Dot p x - γ * sr2Dot hvec x + b2 * (A + v * Z)) + γ * h * v) +
      b2 * tt ≤ Q := by
  set w := sr2Dot p x - γ * sr2Dot hvec x + b2 * (A + v * Z)
  have hpK : -(b2 * (K 0 + K 1 + K 2)) ≤ sr2Dot p K - γ * sr2Dot hvec K := by
    simp only [sr2Dot]
    have h0 := mul_le_mul_of_nonneg_right (hb2i 0) (hK 0)
    have h1 := mul_le_mul_of_nonneg_right (hb2i 1) (hK 1)
    have h2 := mul_le_mul_of_nonneg_right (hb2i 2) (hK 2)
    linarith
  have hLp : sr2Dot p (fun i => Λ * x i) = Λ * sr2Dot p x := by simp [sr2Dot]; ring
  have hLh : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have hΛw : Λ * w ≤ C * max 0 w := sr2CS2_mul_le_max hΛ0 hΛC
  rw [hLh] at hzero
  rw [hQ, hLp]
  have hz2 : γ * (Λ * sr2Dot hvec x) - γ * sr2Dot hvec K = γ * (h * v) := by
    rw [← hzero]; ring
  have hw : Λ * w = Λ * sr2Dot p x - γ * (Λ * sr2Dot hvec x) + b2 * (Λ * (A + v * Z)) := by
    simp only [w]; ring
  have hb := mul_le_mul_of_nonneg_left hKs hb2
  have : γ * h * v = γ * (h * v) := by ring
  have : b2 * (Λ * (A + v * Z) - tt) = b2 * (Λ * (A + v * Z)) - b2 * tt := by ring
  linarith

set_option maxHeartbeats 8000000 in
/-- **The second cone** (the end of `sr2CS2_point`): at a barycenter `p0 ≠ o` with vanishing
`H` projection and nonzero horizontal coordinate `zz`, the radial split and `sr2CS2_cone`
(for either sign of `zz`) give `False`. -/
theorem sr2Bst_cone {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (H1 : SpectralPlacementPrices ℚ (TangentCone hX O)) (v : Fin 3 → TangentCone hX O)
    (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (p0 : TangentCone hX O) (n : Fin 3 → ℝ) (hn0 : ∀ a, 0 < n a) (hn1 : n 0 + n 1 + n 2 = 1)
    (hmin : ∀ y : TangentCone hX O,
      ∑ a, n a * dist p0 (v a) ^ 2 ≤ ∑ a, n a * dist y (v a) ^ 2)
    (hnp0 : 0 < dist (TangentCone.coneData hX O).vertex p0)
    (hH0' : (TangentCone.coneData hX O).pairing p0 (v 0) -
      2 * (TangentCone.coneData hX O).pairing p0 (v 1) +
      (TangentCone.coneData hX O).pairing p0 (v 2) = 0)
    (zz : ℝ) (hzz : zz = ((TangentCone.coneData hX O).pairing p0 (v 2) -
      (TangentCone.coneData hX O).pairing p0 (v 0)) / dist (TangentCone.coneData hX O).vertex p0)
    (hz0 : zz ≠ 0)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e)
    (ht0 : ∀ a, 0 < t a) (hN0 : ∀ a, 0 < srBeta t n a)
    (hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2)
    (bs : ℝ) (hbs : 0 < bs) (n2 : ℝ → Fin 3 → ℝ) (Tst : ℝ → ℝ)
    (hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y (TangentCone.catZero hX O) v p0 s t n e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 * Tst θ)
    (k : Bool) (c U α d0 f : ℝ) (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ zz ^ 2)
    (hm : s 1 < 2 * sr2CS2_m s)
    (hc : 0 < c) (hcb : c ≤ Real.sqrt f * sr2CS2_bp k s f)
    (hU : 1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U) (hα0 : 0 ≤ α) (hα : α ≤ sr2CS2_Ip k s ^ 2 / 6)
    (hsgn : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t n i / bs) (fun i => srBeta t (n2 θ) i / bs) (Tst θ)) :
    False := by
  set hY1 := TangentCone.catZero hX O with hY1def
  obtain ⟨up, um, hop, hu1, hpar, hpair⟩ := sr2CS2_split hX O v p0 hnp0
  set T1 := TangentCone.coneData hX O with hT1def
  set np0 := dist T1.vertex p0 with hnp0def
  have hcoord : (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 0)) -
      (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = -zz / 2 ∧
      (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 2)) -
      (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = zz / 2 := by
    rw [hpair 0, hpair 1, hpair 2, hzz]
    have hn : np0 ≠ 0 := hnp0.ne'
    constructor
    · field_simp; linarith
    · field_simp; linarith
  have hd'_le : dist (TangentCone.log hY1 p0 (v 1)) (TangentCone.log hY1 p0 (v 2)) ≤ s 0 ∧
      dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 2)) ≤ s 1 ∧
      dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 1)) ≤ s 2 :=
    ⟨(TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.1,
     (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.1,
     (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.2⟩
  rcases lt_or_gt_of_ne hz0 with hzn | hzp
  · have hpm : ∀ k, (TangentCone.coneData hY1 p0).pairing um (TangentCone.log hY1 p0 (v k)) =
        -(TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v k)) :=
      fun k => by have := hpar k; unfold ConeData.Parallel at this; linarith
    exact sr2CS2_cone hY1 H1 v hdiag1 p0 n hn0 hn1 hmin um up hop.symm
      (by rw [← hop.1]; exact hu1) (fun k => (hpar k).symm) (-zz) (by linarith)
      (by rw [hpm 0, hpm 1, hpm 2]; constructor <;> linarith [hcoord.1, hcoord.2])
      s t e he he0 hs0 hs1 ht ht0 hN0 hd'_le bs hbs n2 Tst hn2 k ((s 0 - s 2) / s 1) c U α d0 f
      rfl hf (by rw [neg_sq]; exact hfz) hm hc hcb hU hα0 hα hsgn
  · exact sr2CS2_cone hY1 H1 v hdiag1 p0 n hn0 hn1 hmin up um hop hu1 hpar zz hzp hcoord
      s t e he he0 hs0 hs1 ht ht0 hN0 hd'_le bs hbs n2 Tst hn2 k ((s 0 - s 2) / s 1) c U α d0 f
      rfl hf hfz hm hc hcb hU hα0 hα hsgn

end Sr2BstLemmas

end Modular
end APSPResearch
