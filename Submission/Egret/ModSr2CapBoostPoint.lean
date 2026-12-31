/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostPoint of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapBoostFinish
set_option maxHeartbeats 1800000

/-!
# Cap item 2: one spectral point with ordinary and boosted paths (ModSr2CapBoostPoint)

`sr2Bst_point`: a point with the mixed real certificate `Sr2CapPtMix a z` (ModSr2CapBoostDefs)
has a share placement with price `≤ a.price`, in every Zhou placement with these sides. This
generalizes `sr2CS2_point` (`sr2Bst_mix_of_real`) to the radial groups of radial.md and to
`leaf1` leaves (`f > 1`, using `|z| ≤ s₁`).

Proof: the first level (barycenter, identity (2), `Λ ≤ C`, the loss direction `x`) is that of
`sr2CS2_point`. Then:
* ordinary path: `sr2Bst_zero`, `sr2Bst_four`, `sr2Bst_finish` (credit 0);
* boosted path: the guide zero `v₀` with barycenter `P₀` gives `|P₀| ≤ s₁ b* U₀ Z` (else
  `sr2Bst_finish` with `f ≤ Z²`, plus stationarity); at the main zero, (9) is `sr2Rad_eq9`,
  the left half of (10) is `sr2Rad_support` + `sr2Rad_support_scaled` against `P₀`, and the
  leaf's boosted implication gives `f' ≤ z²` and `cr ≤ t`; then `sr2Bst_finish` with `f'`, `cr`.
STATUS (cap item 2, boost agent): everything is proved; the axioms are only propext, Classical.choice and Quot.sound.
* ModSr2CapBoostDefs: the leaf/path predicates; `Sr2CapPtMix` (each loss direction gives
  Ord ∨ Boost); `sr2Bst_mix_of_real`.
* ModSr2CapBoostLemmas/Zero/Finish: the cone, zero, (4) and finish steps.
* ModSr2CapBoostPoint: `sr2Bst_point : Sr2CapPtMix a z → ∃ U, sharePrice … ≤ a.price`.
* ModSr2CapBoostBox: box → real for radial guide/main interval traces (`sr2Bst_guideInterval`,
  `sr2Bst_mainInterval`, using `sr2IvB_boosted`).
* ModSr2CapBoostReal: `sr2Bst_path_core` and `sr2Bst_radial` (the body of CapFinal's
  `Sr2CFRadialOK`, in the same argument order).
Pitfalls: `set hY1 := TangentCone.catZero hX O` before obtaining the split. `Path.boosted` needs
specialized simp sets (`simp [Path.boosted]` exceeds max steps). Use `bq` batches: one unknown
target from another agent fails the whole batch.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstPoint

set_option maxHeartbeats 80000000 in
/-- **One spectral point, ordinary and boosted paths** (cap.md §§2–6, radial.md). -/
theorem sr2Bst_point (a : IncAxes) (F : ZbAxesFacts a)
    (Z : ZhouPlacement)
    (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (f₁ : dist Z.A Z.B = fs z₀ z₁ z₂ z₁) (f₂ : dist Z.A Z.C = fs z₀ z₁ z₂ z₂)
    (f₀ : dist Z.B Z.C ≤ fs z₀ z₁ z₂ z₀)
    (hcell : Sr2CapPtMix a z₀ z₁ z₂) :
    ∃ U : Z.X, capPrice Z.A Z.B Z.C U a ≤ a.price := by
  by_contra hno
  push Not at hno
  have hsf : 0 < sr2CS2_e z₀ z₁ z₂ ∧ ∀ k, 0 < sr2CS2_s z₀ z₁ z₂ k ∧ sr2CS2_s z₀ z₁ z₂ k < 1 ∧
      0 < sr2CS2_t z₀ z₁ z₂ k := sr_simplex_facts z₀ z₁ z₂ hz₀ hz₁ hz₂
  obtain ⟨hJ, μ, m, bs, Cr, hμ0, hμ1, hm0, hm1, hB0, hbs, hCr, hh0, hω, hCdef, hpath⟩ := hcell
  have hs0' : sr2CS2_s z₀ z₁ z₂ 0 = fs z₀ z₁ z₂ z₀ := rfl
  have hs1' : sr2CS2_s z₀ z₁ z₂ 1 = fs z₀ z₁ z₂ z₁ := rfl
  have hs2' : sr2CS2_s z₀ z₁ z₂ 2 = fs z₀ z₁ z₂ z₂ := rfl
  set s := sr2CS2_s z₀ z₁ z₂ with hsdef
  set e := sr2CS2_e z₀ z₁ z₂ with hedef
  set t := sr2CS2_t z₀ z₁ z₂ with htdef
  have he : e = s 0 + s 1 + s 2 - 2 := rfl
  have ht : ∀ k, t k = 2 * s k - e := fun _ => rfl
  have he0 : 0 < e := hsf.1
  have hs0 : ∀ k, 0 < s k := fun k => (hsf.2 k).1
  have hs1 : ∀ k, s k ≤ 1 := fun k => (hsf.2 k).2.1.le
  have ht0 : ∀ k, 0 < t k := fun k => (hsf.2 k).2.2
  have hΔ : 0 < fDelta z₀ z₁ z₂ := zb_fDelta_pos z₀ z₁ z₂ hz₀ hz₁ hz₂
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  have hUHH : 0 < srUForm s t e (sr2CS2_H t) (sr2CS2_H t) := by
    have h := hh0; simp only [sr2CS2_h] at h; rw [← hGdef] at h
    exact (div_pos_iff_of_pos_right hG).mp h
  have hUHP : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) = 0 := by
    have h1 : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) =
        srUForm s t e (sr2CS2_H t) srZ - sr2CS2_a s t e * srUForm s t e (sr2CS2_H t) (sr2CS2_H t) := by
      simp only [sr2CS2_P, srUForm, Fin.sum_univ_three]; ring
    rw [h1, sr2CS2_a, div_mul_cancel₀ _ hUHH.ne']; ring
  have hUPH : srUForm s t e (sr2CS2_P s t e) (sr2CS2_H t) = 0 := by
    rw [srUForm_symm]; exact hUHP
  have hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0 := by
    simp only [sr2CS2_H]; linear_combination t 1 * srHvec_sum
  have hPs_sum : sr2CS2_P s t e 0 + sr2CS2_P s t e 1 + sr2CS2_P s t e 2 = 0 := by
    simp only [sr2CS2_P]; linear_combination srZ_sum - sr2CS2_a s t e * hHs_sum
  -- 1. First barycenter `O` and identity (2).
  have hX := zb_catZero Z.X
  obtain ⟨O, hO_min, _⟩ := modCat0_barycenter_done (X := Z.X) (k := 3) (zbSites Z) m hm0 (by norm_num)
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O
  set v : Fin 3 → TangentCone hX O := fun k => TangentCone.log hX O (zbSites Z k)
  obtain ⟨H1, hH1⟩ := zt_logPrices Z.Q hX O
  have hs_eq : ({zbSites Z 0, zbSites Z 1, zbSites Z 2} : Finset Z.X) = {Z.A, Z.B, Z.C} := by
    ext x; simp only [zbSites, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; tauto
  have hdiagZ : Z.Q.diagonal {zbSites Z 0, zbSites Z 1, zbSites Z 2} ≤ 1 := by
    rw [hs_eq]; exact Z.norm
  have hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1 := by
    have h1 := hH1 (zbSites Z); rw [zt_image_fin3, zt_image_fin3] at h1; exact h1.trans hdiagZ
  set r : Fin 3 → ℝ := fun k => dist O (zbSites Z k)
  set d : Fin 3 → ℝ := ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)]
  have hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2 := by
    refine ⟨(TangentCone.dist_log_le hX O _ _).trans ?_,
            (TangentCone.dist_log_le hX O _ _).trans ?_,
            (TangentCone.dist_log_le hX O _ _).trans ?_⟩
    · rw [hs0']; simp only [zbSites, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; rw [dist_comm]; exact f₀
    · rw [hs1']; simp only [zbSites, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; exact f₁.le
    · rw [hs2']; simp only [zbSites, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons]; exact f₂.le
  have hY_nonneg := sr_barycenter_divLoss_nonneg hX Z.Q (zbSites Z) hdiagZ O m hm0 hm1 hO_min s t e
    rfl he0 hs0 hs1 ht ht0 hB0 hd_le_s
  obtain ⟨Y1, hY1eq⟩ : ∃ Y1 : Fin 3 → ℝ,
      Y1 = fun k => srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := ⟨_, rfl⟩
  have hY1nn : ∀ k, 0 ≤ Y1 k := fun k => by rw [hY1eq]; exact hY_nonneg.2.2 k
  have heq2 : ∑ i : Fin 3, μ i * r i ^ 2 = srV s t e μ +
      srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) -
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) * Y1 k := by
    rw [hY1eq]
    exact sr2CS2_eq2 s t μ m r d e he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne' (ht0 2).ne'
      hμ1 hm1
  have hJ_eq : priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂ =
      a.price - (0 * s 0 + ((a.w : ℝ) - a.p) * s 1 + ((a.l : ℝ) - a.q) * s 2) := by
    rw [hs0', hs1', hs2']; unfold priceJ; simp only [fs]; field_simp [hΔ.ne']
  have hlin : priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂ <
      (a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2 := by
    have hlt := hno O; unfold capPrice at hlt
    have hr0 : r 0 = dist O Z.A := rfl
    have hr1 : r 1 = dist O Z.C := rfl
    have hr2 : r 2 = dist O Z.B := rfl
    rw [hJ_eq, hr0, hr1, hr2, hs1', hs2', ← f₁, ← f₂]; linarith
  have hcs : ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 ≤
      ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) *
        (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) := by
    have hdiff : ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) *
          (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) -
          ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 =
        ((a.t : ℝ) * r 1 * μ 1 - (a.q : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 1) +
        ((a.t : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 2) +
        ((a.q : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 1 * μ 1) ^ 2 / (μ 1 * μ 2) := by
      field_simp [(hμ0 0).ne', (hμ0 1).ne', (hμ0 2).ne']; ring
    have : 0 ≤ ((a.t : ℝ) * r 1 * μ 1 - (a.q : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 1) +
        ((a.t : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 2) +
        ((a.q : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 1 * μ 1) ^ 2 / (μ 1 * μ 2) := by
      have := mul_pos (hμ0 0) (hμ0 1); have := mul_pos (hμ0 0) (hμ0 2)
      have := mul_pos (hμ0 1) (hμ0 2); positivity
    linarith
  have hden_pos : 0 < (a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2 := by
    have hp_pos : (0 : ℝ) < a.p := by
      simp only [IncAxes.p]; push_cast; linarith [F.d_pos, F.d_lt_m]
    linarith [div_nonneg (sq_nonneg (a.t : ℝ)) (hμ0 0).le, div_nonneg (sq_nonneg (a.q : ℝ)) (hμ0 1).le,
      div_pos (sq_pos_of_pos hp_pos) (hμ0 2)]
  have hJsq : (priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 /
      ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) ≤
      ∑ i : Fin 3, μ i * r i ^ 2 := by
    have hsq_lt : (priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 <
        ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 := by
      nlinarith [div_nonneg hJ hΔ.le]
    rw [div_le_iff₀ hden_pos, Fin.sum_univ_three]; linarith
  -- `Λ = ω·L ≤ C`
  set Lc : Fin 3 → ℝ := fun k => srBeta t m k * Y1 k / (G * bs ^ 2) with hLcdef
  have hLc0 : ∀ k, 0 ≤ Lc k := fun k => div_nonneg (mul_nonneg (hB0 k).le (hY1nn k)) hGb.le
  have hωp : ∀ k, 0 < 2 * srBeta t μ k / srBeta t m k - 1 := fun k => by
    rw [sub_pos, one_lt_div (hB0 k)]; exact hω k
  set Λ := ∑ k, (2 * srBeta t μ k / srBeta t m k - 1) * Lc k with hΛdef
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun k _ => mul_nonneg (hωp k).le (hLc0 k)
  have hΛ_eq : Λ * (G * bs ^ 2) =
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) * Y1 k := by
    have hb0 := (hB0 0).ne'; have hb1 := (hB0 1).ne'; have hb2 := (hB0 2).ne'
    simp only [hΛdef, hLcdef, Fin.sum_univ_three]
    field_simp
  have hΛC : Λ ≤ Cr := by
    have h1 : Λ * (G * bs ^ 2) ≤ Cr * (G * bs ^ 2) := by
      rw [hΛ_eq]; linarith
    exact le_of_mul_le_mul_right h1 hGb
  -- the loss direction `x`
  obtain ⟨x, hx0, hxω, hxL⟩ : ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
      ∑ i, (2 * srBeta t μ i / srBeta t m i - 1) * x i = 1 ∧ ∀ i, Λ * x i = Lc i := by
    by_cases hΛp : 0 < Λ
    · refine ⟨fun i => Lc i / Λ, fun i => div_nonneg (hLc0 i) hΛp.le, ?_,
        fun i => by field_simp⟩
      have : ∑ i, (2 * srBeta t μ i / srBeta t m i - 1) * (Lc i / Λ) = Λ / Λ := by
        rw [hΛdef, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact div_self hΛp.ne'
    · have hΛz : Λ = 0 := le_antisymm (not_lt.mp hΛp) hΛ0
      have hsum := hΛz; rw [hΛdef, Fin.sum_univ_three] at hsum
      have t0 := mul_nonneg (hωp 0).le (hLc0 0); have t1 := mul_nonneg (hωp 1).le (hLc0 1)
      have t2 := mul_nonneg (hωp 2).le (hLc0 2)
      have hL : ∀ i, Lc i = 0 := by
        intro i
        have hi : (2 * srBeta t μ i / srBeta t m i - 1) * Lc i = 0 := by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        rcases mul_eq_zero.mp hi with h | h
        · exact absurd h (hωp i).ne'
        · exact h
      refine ⟨fun i => if i = 0 then 1 / (2 * srBeta t μ 0 / srBeta t m 0 - 1) else 0,
        fun i => ?_, ?_, fun i => by rw [hL i, hΛz, zero_mul]⟩
      · dsimp only
        split_ifs
        · exact (one_div_pos.mpr (hωp 0)).le
        · exact le_rfl
      · dsimp only
        rw [Fin.sum_univ_three, if_pos rfl, if_neg (show (1 : Fin 3) ≠ 0 by decide),
          if_neg (show (2 : Fin 3) ≠ 0 by decide), mul_zero, mul_zero, add_zero, add_zero]
        exact mul_one_div_cancel (hωp 0).ne'
  -- 2. Common data for the paths.
  have hxL' : ∀ i, Λ * x i =
      srBeta t m i * sr2Bst_Y1 hX O v s t m r e i / (sr2CS2_G t e * bs ^ 2) := by
    intro i; rw [hxL i]; simp only [hLcdef, hY1eq]; rfl
  have hr : ∀ k, T1.normSq (v k) = r k ^ 2 := fun k =>
    TangentCone.normSq_log (h := hX) (o := O) (zbSites Z k)
  have hPm : ∀ p : TangentCone hX O, ∑ k, m k * T1.pairing p (v k) ≤ 0 := fun p =>
    zb_wpairing_cone hX O (zbSites Z) m (fun k => (hm0 k).le) hO_min p
  have hP0 : ∀ p : TangentCone hX O, dist T1.vertex p = 0 → ∀ k, T1.pairing p (v k) = 0 :=
    fun p h k => by rw [← dist_eq_zero.mp h]; exact T1.pairing_vertex _
  have hs1p : 0 < s 1 := hs0 1
  rcases hpath x hx0 hxω with hord | hbst
  · -- ordinary path
    obtain ⟨ε, u0, lam, hε, vlo, vhi, M, rr, hvlo, hvhi, hM0, hrr0, hM, hrr, htlo, hthi, hIcc⟩ :=
      hord
    obtain ⟨vs, hvs, p0, hn0, hn1, hmin, hH0', hnsq, hPP, hzero, hKc0, hKcs⟩ :=
      sr2Bst_zero hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 r hr hd_le_s m hm1 hB0 hPm bs Cr Λ
        hbs hΛ0 hΛC hh0 hUHP hHs_sum hPs_sum x hxL' ε u0 lam vlo vhi M rr hε hvlo hvhi hM0 hrr0
        hM hrr htlo hthi (fun w hw => ⟨(hIcc w hw).1, (hIcc w hw).2.1⟩)
    obtain ⟨hu, hN, γ, b2, f, hb2, hb2i, hf0, hfdef, hleaf⟩ := hIcc vs hvs
    obtain ⟨hnp0, hfz, -⟩ := sr2Bst_four s t m x (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs)
      (fun k => T1.pairing p0 (v k)) e bs Cr Λ ε u0 lam vs (dist T1.vertex p0) γ b2 f he0 hs1p
      ht0 hbs hε hu hΛ0 hΛC dist_nonneg (hP0 p0) (hPm p0) hnsq hH0' hPP hzero hKc0 hKcs hb2 hb2i
      hf0 hfdef
    refine sr2Bst_finish hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 hd_le_s m hm1 hB0 bs Cr Λ
      hbs hΛ0 hΛC hHs_sum x ε u0 lam vs hN p0 hn0 hn1 hmin hH0' hzero 0 ?_ hnp0 f hfz hleaf
    rw [hKcs]
    have := div_nonpos_of_nonpos_of_nonneg (hPm p0) hGb.le
    linarith
  · -- boosted path: the guide first
    obtain ⟨ε, u0, lam, U0, Zl, hε, hU0, hZl, hguide, hmain⟩ := hbst
    obtain ⟨glo, ghi, gM, grr, hglo, hghi, hgM0, hgrr0, hgM, hgrr, hgtlo, hgthi, hgIcc⟩ := hguide
    obtain ⟨v0, hv0, pg, hgn0, hgn1, hgmin, hgH0', hgnsq, -, hgzero, -, hgKcs⟩ :=
      sr2Bst_zero hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 r hr hd_le_s m hm1 hB0 hPm bs Cr Λ
        hbs hΛ0 hΛC hh0 hUHP hHs_sum hPs_sum x hxL' ε U0 0 glo ghi gM grr hε hglo hghi hgM0
        hgrr0 hgM hgrr hgtlo hgthi (fun w hw => ⟨(hgIcc w hw).1, (hgIcc w hw).2.1⟩)
    obtain ⟨-, hgN, fg, hfgZ, hgleaf⟩ := hgIcc v0 hv0
    have hr0 : dist T1.vertex pg ≤ s 1 * bs * U0 * Zl := by
      rcases lt_or_eq_of_le (dist_nonneg : 0 ≤ dist T1.vertex pg) with hpos | h0
      · set npg := dist T1.vertex pg with hnpg
        set zg := (T1.pairing pg (v 2) - T1.pairing pg (v 0)) / npg with hzg
        have hzlt : |zg| < Zl * s 1 := by
          by_contra hge
          push Not at hge
          refine sr2Bst_finish hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 hd_le_s m hm1 hB0 bs
            Cr Λ hbs hΛ0 hΛC hHs_sum x ε U0 0 v0 hgN pg hgn0 hgn1 hgmin hgH0' hgzero 0 ?_ hpos fg
            ?_ hgleaf
          · rw [hgKcs]
            have := div_nonpos_of_nonpos_of_nonneg (hPm pg) hGb.le
            linarith
          · have h1 : (Zl * s 1) ^ 2 ≤ zg ^ 2 := by
              rw [← sq_abs zg]; exact pow_le_pow_left₀ (by positivity) hge 2
            have h2 : fg * s 1 ^ 2 ≤ Zl ^ 2 * s 1 ^ 2 :=
              mul_le_mul_of_nonneg_right hfgZ (by positivity)
            have h3 : (Zl * s 1) ^ 2 = Zl ^ 2 * s 1 ^ 2 := by ring
            linarith
        have hPPg := (sr2Bst_PP_eq s t (fun k => T1.pairing pg (v k)) e hgH0').1
        have hPPz : ∑ k, sr2CS2_P s t e k * T1.pairing pg (v k) = zg * npg := by
          rw [hPPg, hzg]; field_simp
        have hεz : ε * zg ≤ |zg| := by
          rcases hε with rfl | rfl
          · rw [one_mul]; exact le_abs_self zg
          · rw [neg_one_mul]; exact neg_le_abs zg
        have hst : npg ^ 2 ≤ bs * U0 * (ε * zg) * npg := by
          have h := hgnsq
          rw [hPPz] at h
          have hm := hPm pg
          have e1 : bs * (ε * (U0 + 0 * v0) * (zg * npg)) = bs * U0 * (ε * zg) * npg := by ring
          rw [e1] at h
          linarith
        have h2 : bs * U0 * (ε * zg) * npg ≤ bs * U0 * (Zl * s 1) * npg := by
          have : ε * zg ≤ Zl * s 1 := hεz.trans hzlt.le
          have hb : 0 ≤ bs * U0 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hb) hpos.le
        have h3 : npg * npg ≤ (s 1 * bs * U0 * Zl) * npg := by
          have : npg ^ 2 = npg * npg := by ring
          have : bs * U0 * (Zl * s 1) * npg = (s 1 * bs * U0 * Zl) * npg := by ring
          linarith
        exact le_of_mul_le_mul_right h3 hpos
      · rw [← h0]; positivity
    -- the main path
    obtain ⟨vlo, vhi, M, rr, hvlo, hvhi, hM0, hrr0, hM, hrr, htlo, hthi, hIcc⟩ := hmain
    obtain ⟨vs, hvs, p0, hn0, hn1, hmin, hH0', hnsq, hPP, hzero, hKc0, hKcs⟩ :=
      sr2Bst_zero hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 r hr hd_le_s m hm1 hB0 hPm bs Cr Λ
        hbs hΛ0 hΛC hh0 hUHP hHs_sum hPs_sum x hxL' ε u0 lam vlo vhi M rr hε hvlo hvhi hM0 hrr0
        hM hrr htlo hthi (fun w hw => ⟨(hIcc w hw).1, (hIcc w hw).2.1⟩)
    obtain ⟨hu, hN, γ, b2, f, f', cr, hb2, hb2i, hf0, hfdef, himp, hleaf⟩ := hIcc vs hvs
    obtain ⟨hnp0, -, hbasic⟩ := sr2Bst_four s t m x (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs)
      (fun k => T1.pairing p0 (v k)) e bs Cr Λ ε u0 lam vs (dist T1.vertex p0) γ b2 f he0 hs1p
      ht0 hbs hε hu hΛ0 hΛC dist_nonneg (hP0 p0) (hPm p0) hnsq hH0' hPP hzero hKc0 hKcs hb2 hb2i
      hf0 hfdef
    set np0 := dist T1.vertex p0 with hnp0def
    set npg := dist T1.vertex pg with hnpgdef
    set Pm := ∑ k, m k * T1.pairing p0 (v k) with hPmdef
    set PP := ∑ k, sr2CS2_P s t e k * T1.pairing p0 (v k) with hPPdef
    set u := u0 + lam * vs with hudef
    obtain ⟨hPPe, hPHe⟩ := sr2Bst_PP_eq s t (fun k => T1.pairing p0 (v k)) e hH0'
    -- (9)
    have h9 := sr2Rad_eq9 G bs (s 1) np0 Pm (ε * PP) 0 u vs hG hbs hs1p hnp0 rfl
      (by rw [hnsq]; ring) (hPm p0)
    dsimp only at h9
    obtain ⟨h9a, h9t, -, hruz⟩ := h9
    -- `0 < z ≤ 1`
    set w := (T1.pairing p0 (v 2) - T1.pairing p0 (v 0)) / np0 with hwdef
    have hwabs : |w| ≤ s 1 := (sr2Bst_zabs T1 p0 (v 0) (v 2) hnp0).trans hd_le_s.2.1
    have hPPe' : PP = T1.pairing p0 (v 2) - T1.pairing p0 (v 0) := hPPe
    have hzw : ε * PP / (s 1 * np0) * s 1 = ε * w := by
      rw [hwdef, hPPe']; field_simp
    have hrpos : 0 < np0 / (s 1 * bs) := by positivity
    have hz0 : 0 < ε * PP / (s 1 * np0) :=
      pos_of_mul_pos_right (lt_of_lt_of_le hrpos hruz) hu.le
    have hz1 : ε * PP / (s 1 * np0) ≤ 1 := by
      have hεw : ε * w ≤ |w| := by
        rcases hε with rfl | rfl
        · rw [one_mul]; exact le_abs_self w
        · rw [neg_one_mul]; exact neg_le_abs w
      have : ε * PP / (s 1 * np0) * s 1 ≤ 1 * s 1 := by rw [hzw, one_mul]; linarith
      exact le_of_mul_le_mul_right this hs1p
    -- (10), left half
    set Q := T1.scale (1 / np0) p0 with hQdef
    have hk : (0 : ℝ) ≤ 1 / np0 := by positivity
    have hQ : T1.normSq Q = 1 := by
      rw [T1.normSq_scale hk]; show (1 / np0) ^ 2 * np0 ^ 2 = 1; field_simp
    have hsup := sr2Rad_support T1 v (sr2Bst_n s t m e bs ε U0 0 v0)
      (by simpa [Fin.sum_univ_three] using hgn1) pg hgmin Q hQ
    have hsum : ∑ i, sr2Bst_n s t m e bs ε U0 0 v0 i * T1.pairing (v i) Q =
        (Pm + bs * U0 * (ε * PP) + bs * v0 * 0) / np0 := by
      have e1 : ∀ i, T1.pairing (v i) Q = T1.pairing p0 (v i) / np0 := fun i => by
        rw [T1.pairing_comm, hQdef, T1.pairing_scale_left hk]; ring
      simp only [e1]
      have hPH' := hPHe
      simp only [hPmdef, hPPdef, sr2Bst_n, Fin.sum_univ_three] at hPH' ⊢
      field_simp
      linear_combination (bs * v0) * hPH'
    rw [hsum, div_le_iff₀ hnp0] at hsup
    have h10 := sr2Rad_support_scaled G bs (s 1) np0 Pm (ε * PP) 0 v0 U0 npg hG hbs hs1p hnp0 rfl
      (by linarith)
    dsimp only at h10
    have h10r : npg / (s 1 * bs) ≤ U0 * Zl := by
      rw [div_le_iff₀ (by positivity)]; linarith
    obtain ⟨hf'z, hcrt⟩ := himp _ _ _ _ _ hz0 hz1 hrpos hruz h9a h9t h10 h10r hbasic
    refine sr2Bst_finish hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 hd_le_s m hm1 hB0 bs Cr Λ
      hbs hΛ0 hΛC hHs_sum x ε u0 lam vs hN p0 hn0 hn1 hmin hH0' hzero cr ?_ hnp0 f' ?_ hleaf
    · rw [hKcs]
      have : Pm / (G * bs ^ 2) = -(-Pm / (G * bs ^ 2)) := by ring
      linarith
    · have hsq : (ε * PP / (s 1 * np0)) ^ 2 * s 1 ^ 2 = w ^ 2 := by
        have : (ε * w) ^ 2 = w ^ 2 := by rcases hε with rfl | rfl <;> ring
        rw [← this, ← hzw]; ring
      have := mul_le_mul_of_nonneg_right hf'z (by positivity : (0 : ℝ) ≤ s 1 ^ 2)
      linarith

end Sr2BstPoint

end Modular
end APSPResearch
