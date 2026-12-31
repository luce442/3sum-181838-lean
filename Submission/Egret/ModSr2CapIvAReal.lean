/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvAReal of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvAEdges
import Submission.Egret.ModSr2CapSound2Seven
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part A: `corners` in the shape of `Sr2CornerReal` (ModSr2CapIvAReal)

`sr2IvA_corners`: a passing `corners box c ratio d plus alpha` call yields real coefficients
`W` enclosed by the result with `W < 1` and `Sr2CornerReal s t W e X c U α d₀ plus`
(ModSr2CapSound2Seven), from `sr2IvA_corners_plus` (ModSr2CapIvACorner) and
`sr2IvA_corners_minus` (ModSr2CapIvAEdges) plus the two cut tests at `.724`.
-/

/-!
# STATUS (the cap checker interval soundness, part A: dual / corners / cornerEdges / edgeIter)

All files build. They contain no sorry, axiom or native_decide. The files are
ModSr2CapIvABase → IvADual; IvABase → IvACorner → IvAEdges → IvAReal (+ ModSr2CapSound2Seven).

**Proved.**
* `sr2IvA_dual_direct`, `sr2IvA_dual_inter`, `sr2IvA_dual_sound`, `sr2IvA_dual_wpos` (IvADual):
  `dual = true` excludes the two alternatives of cap.md §6 at every `v ∈ [vlo, vhi]`.
  Positivity of `N(vlo), N(vhi)` is a hypothesis (it comes from mkPath's `okEnd` plus
  linearity).
* `sr2IvA_tangentLine` (IvACorner): the plane (6) for `C = CI.lo/T` and some `D ∈ DI`, with
  `D = d/U` on the dU branch and `0 ≤ D` when `0 ≤ d.hi`.
* `sr2IvA_cornerF/_cornerAxis/_cornerEdge/_cut`, `sr2IvA_corners_plus` (IvACorner).
* `sr2IvA_edgeIter`, `sr2IvA_iter_fix`, `sr2IvA_cornerEdges`, `sr2IvA_corners_minus` (IvAEdges).
* `sr2IvA_corners` (this file): `corners = some WI` gives `W ∈ WI`, `W < 1` and
  `Sr2CornerReal s t W e Xb c U α d0 plus`.

**Remaining.** None for this item. The composition consumes `sr2IvA_corners` and `sr2IvA_dual_*`.

**Pitfalls.**
* `split_ifs` on the big `corners` term exceeds the simp step limit. Use `by_cases` with
  `rw [if_pos/if_neg]`, then peel the binds with `Option.bind_eq_some_iff.mp` and
  `Option.bind_some`.
* A `do` block with `let x ← if … then … else …` duplicates its continuation into both
  branches. Unfold, then `split_ifs` first (tangentLine).
* `minLo`/`lower` results are points, but `.lo` and `.hi` agree only by defeq. Use
  `sr2IvA_mlo_a`/`sr2IvA_mlo_mem` (stated on `.lo`) to avoid `exact_mod_cast` metavariable
  failures.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvAReal

/-- `corners` checks `e > 0`. -/
theorem sr2IvA_corners_e_pos {box : Box} {cI UI dI alphaI : SrIval} {plus : Bool} {WI : V3}
    (h : corners box cI UI dI plus alphaI = some WI) : 0 < box.e.lo := by
  simp only [corners, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨_, -, hck, -⟩ := h
  exact hck.1.1.1.1.1.1

/-- The cut tests and the core of (7) give `Sr2CornerReal`. -/
theorem sr2IvA_real_of_core {s t W : Fin 3 → ℝ} {e X c U α d0 : ℝ} {plus : Bool}
    (he0 : 0 < e) (hes : ∀ i, e < s i) (hte : ∀ i, t i = 2 * s i - e) (hW : ∀ i, W i < 1)
    (hc0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000))
    (hc2 : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000))
    (hcore : Sr2IvACore s t W e X c U α d0 plus) : Sr2CornerReal s t W e X c U α d0 plus := by
  intro x hx0 _ hx1 hY hang
  have ht0 : ∀ i, 0 < t i := fun i => by rw [hte i]; linarith [hes i]
  have hnn : ∀ i, 0 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i => by
    apply mul_nonneg (by linarith [hW i])
    rw [← sr2F_zero (s i) e (t i) (he0.trans (hes i)).le]
    exact srF_monoOn he0 (ht0 i) (Set.mem_Ici.mpr le_rfl) (hx0 i) (hx0 i)
  have hPhi : sr2Phi s t W e x = (1 - W 0) * srF (s 0) e (t 0) (x 0) +
      (1 - W 1) * srF (s 1) e (t 1) (x 1) + (1 - W 2) * srF (s 2) e (t 2) (x 2) := by
    simp [sr2Phi, Fin.sum_univ_three]
  have hcut : ∀ i, 724 / 1000 ≤ x i → 1 ≤ (1 - W i) * srF (s i) e (t i) (724 / 1000) →
      1 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i hi h1 =>
    h1.trans (mul_le_mul_of_nonneg_left (srF_monoOn he0 (ht0 i)
      (show (724 / 1000 : ℝ) ∈ Set.Ici (0:ℝ) by norm_num) ((by norm_num : (0:ℝ) ≤ 724 / 1000).trans hi)
      hi) (by linarith [hW i]))
  by_cases h0 : x 0 < 724 / 1000
  · by_cases h2 : x 2 < 724 / 1000
    · exact hcore x hx0 hx1 hY (hang h0 h2)
    · rw [hPhi]; linarith [hcut 2 (not_lt.mp h2) hc2, hnn 0, hnn 1]
  · rw [hPhi]; linarith [hcut 0 (not_lt.mp h0) hc0, hnn 1, hnn 2]

/-- `F` is concave with `F(0) = 0`: `x F(c) ≤ c F(x)` on `0 ≤ x ≤ c`. -/
theorem sr2IvA_srF_frac {s e t c x : ℝ} (hs : 0 < s) (het : 0 < e * t) (hx0 : 0 ≤ x)
    (hxc : x ≤ c) : x * srF s e t c ≤ c * srF s e t x := by
  unfold srF
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ het.le
  rcases le_total x s with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total c s with h2 | h2
    · rw [min_eq_left h2]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxc)]
    · rw [min_eq_right h2]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1),
        mul_nonneg hx0 (sub_nonneg.mpr h2), mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)]
  · rw [min_eq_right h1, min_eq_right (h1.trans hxc)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxc) (mul_nonneg hs.le hs.le)]

/-- **`sum_clip`**: the cut tests and the core of (7) give `Sr2CornerRealS` (cap.md §4: when
`x₀ + x₂ ≥ .724` with both below `.724`, concavity of `F` and the cut tests give (7)). -/
theorem sr2IvA_realS_of_core {s t W : Fin 3 → ℝ} {e X c U α d0 : ℝ} {plus : Bool}
    (he0 : 0 < e) (hes : ∀ i, e < s i) (hte : ∀ i, t i = 2 * s i - e) (hW : ∀ i, W i < 1)
    (hc0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000))
    (hc2 : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000))
    (hcore : Sr2IvACore s t W e X c U α d0 plus) : Sr2CornerRealS s t W e X c U α d0 plus := by
  intro x hx0 _ hx1 hY hang
  have ht0 : ∀ i, 0 < t i := fun i => by rw [hte i]; linarith [hes i]
  have hnn : ∀ i, 0 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i => by
    apply mul_nonneg (by linarith [hW i])
    rw [← sr2F_zero (s i) e (t i) (he0.trans (hes i)).le]
    exact srF_monoOn he0 (ht0 i) (Set.mem_Ici.mpr le_rfl) (hx0 i) (hx0 i)
  have hPhi : sr2Phi s t W e x = (1 - W 0) * srF (s 0) e (t 0) (x 0) +
      (1 - W 1) * srF (s 1) e (t 1) (x 1) + (1 - W 2) * srF (s 2) e (t 2) (x 2) := by
    simp [sr2Phi, Fin.sum_univ_three]
  have hcut : ∀ i, 724 / 1000 ≤ x i → 1 ≤ (1 - W i) * srF (s i) e (t i) (724 / 1000) →
      1 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i hi h1 =>
    h1.trans (mul_le_mul_of_nonneg_left (srF_monoOn he0 (ht0 i)
      (show (724 / 1000 : ℝ) ∈ Set.Ici (0:ℝ) by norm_num) ((by norm_num : (0:ℝ) ≤ 724 / 1000).trans hi)
      hi) (by linarith [hW i]))
  -- below the cut: `.724 · (1 − W_i) F_i(x_i) ≥ x_i`
  have hfrac : ∀ i, x i ≤ 724 / 1000 → 1 ≤ (1 - W i) * srF (s i) e (t i) (724 / 1000) →
      x i ≤ 724 / 1000 * ((1 - W i) * srF (s i) e (t i) (x i)) := fun i hi h1 => by
    have hW0 : 0 ≤ 1 - W i := by linarith [hW i]
    have h2 := sr2IvA_srF_frac (s := s i) (e := e) (t := t i) (he0.trans (hes i))
      (mul_pos he0 (ht0 i)) (hx0 i) hi
    have h3 : x i * 1 ≤ x i * ((1 - W i) * srF (s i) e (t i) (724 / 1000)) :=
      mul_le_mul_of_nonneg_left h1 (hx0 i)
    have h4 := mul_le_mul_of_nonneg_left h2 hW0
    nlinarith
  by_cases h0 : x 0 < 724 / 1000
  · by_cases h2 : x 2 < 724 / 1000
    · by_cases hs : x 0 + x 2 < 724 / 1000
      · exact hcore x hx0 hx1 hY (hang hs)
      · have f0 := hfrac 0 h0.le hc0
        have f2 := hfrac 2 h2.le hc2
        rw [hPhi]; linarith [hnn 1, not_lt.mp hs]
    · rw [hPhi]; linarith [hcut 2 (not_lt.mp h2) hc2, hnn 0, hnn 1]
  · rw [hPhi]; linarith [hcut 0 (not_lt.mp h0) hc0, hnn 1, hnn 2]

/-- **`corners` in real geometry** (cap.md §5, edges.md): for the box reals (`s₁ = 1`,
`t = 2s − e`, `e < s`, `Xb = (S₀ − S₂)/S₁` enclosed by `box.X`) and the angular inputs `c`
(a point), `U ≥ 1`, `α ≥ 0`, `d₀ = thr/1000`, a passing `corners` call yields real coefficients
`W` enclosed by its result, with `W < 1` and `Sr2CornerReal s t W e Xb c U α d₀ plus`. -/
theorem sr2IvA_corners {box : Box} {cI UI dI alphaI : SrIval} {plus : Bool} {WI : V3}
    (h : corners box cI UI dI plus alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i) (hs1 : s 1 = 1)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hc0 : 0 < c)
    (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α) (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      Sr2CornerReal s t W e Xb c U α d0 plus := by
  have he0 : 0 < e := sr2IvA_pos he (sr2IvA_corners_e_pos h)
  cases plus with
  | true =>
    obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
      sr2IvA_corners_plus h hs ht he hX hte hes hc hc0 hU hU1 hα hα0 hd
    exact ⟨W, hWm, hW1, sr2IvA_real_of_core he0 hes hte hW1 hc0' hc2' hcore⟩
  | false =>
    obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
      sr2IvA_corners_minus h hs ht he hX hte hes hs1 hc hcpt hc0 hU hU1 hα hα0 hd
    exact ⟨W, hWm, hW1, sr2IvA_real_of_core he0 hes hte hW1 hc0' hc2' hcore⟩

/-- `corners` for a group with `sum_clip = k`: the corner predicate `Sr2CornerRealK k`. -/
theorem sr2IvA_cornersK (k : Bool) {box : Box} {cI UI dI alphaI : SrIval} {plus : Bool} {WI : V3}
    (h : corners box cI UI dI plus alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i) (hs1 : s 1 = 1)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hc0 : 0 < c)
    (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α) (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      Sr2CornerRealK k s t W e Xb c U α d0 plus := by
  cases k with
  | false => exact sr2IvA_corners h hs ht he hX hte hes hs1 hc hcpt hc0 hU hU1 hα hα0 hd
  | true =>
    have he0 : 0 < e := sr2IvA_pos he (sr2IvA_corners_e_pos h)
    cases plus with
    | true =>
      obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
        sr2IvA_corners_plus h hs ht he hX hte hes hc hc0 hU hU1 hα hα0 hd
      exact ⟨W, hWm, hW1, sr2IvA_realS_of_core he0 hes hte hW1 hc0' hc2' hcore⟩
    | false =>
      obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
        sr2IvA_corners_minus h hs ht he hX hte hes hs1 hc hcpt hc0 hU hU1 hα hα0 hd
      exact ⟨W, hWm, hW1, sr2IvA_realS_of_core he0 hes hte hW1 hc0' hc2' hcore⟩

end Sr2IvAReal

end Modular
end APSPResearch
