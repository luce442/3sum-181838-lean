/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvACorner of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvABase
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part A: `corners` (ModSr2CapIvACorner)

Soundness of the `cornerF`, `cornerAxis`, `cornerEdge` and `corners` (ModSr2CapMove §3) in
real geometry (cap.md §5, `sr2Corner_basic` of ModSr2CapSound5).

* `sr2IvA_cornerF`, `sr2IvA_cornerAxis`, `sr2IvA_cornerEdge`: the three vertex tests.
* `Sr2IvACornerOK s t W e X C D a b`: the conclusion of `sr2Corner_basic` ((7) for every point
  above both planes `Y ≥ 0`, `Y ≥ C(H − Dq)`).
* `sr2IvA_corners_plus`: `corners … true … = some W` gives `W < 1`, the two cut tests at `.724`,
  and `Sr2IvACornerOK … Xb C D 0 2` for all reals enclosed by the box, by `W` and by the
  `(C, D)` of `tangentLine`.
* `sr2IvA_corners_minus_basic`: the same in the minus case (`a = 2`, `b = 0`, `X' = −Xb`) when
  the code takes the basic route (`B₀ > 0`, or `X' ≥ 0` up to rounding). The edges route is
  in ModSr2CapIvAEdges.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvACorner

/-- `cornerF`: domain and enclosure of the unclipped `F_i(x)`. -/
theorem sr2IvA_cornerF {box : Box} {i : ℕ} {xI R : SrIval} (h : cornerF box i xI = some R)
    {s e t x : ℝ} (hs : (box.s.get i).mem s) (he : box.e.mem e) (ht : (box.t.get i).mem t)
    (hx : xI.mem x) :
    0 ≤ x ∧ x < s ∧ 0 < e * t ∧ R.mem (x * (2 * s - x) / (e * t)) := by
  simp only [cornerF, Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h⟩ := h
  have hm := mem_mul hx (mem_sub (mem_mulInt (n := 2) hs) hx)
  push_cast at hm
  obtain ⟨hpos, hR⟩ := mem_div hm (mem_mul he ht) h
  exact ⟨sr2IvA_nonneg hx h0, by linarith [sr2IvA_pos (mem_sub hs hx) h1], hpos, hR⟩

/-- `cornerF` as a lower bound for `F_i = srF`. -/
theorem sr2IvA_cornerF_le {box : Box} {i : ℕ} {xI R : SrIval} (h : cornerF box i xI = some R)
    {s e t x : ℝ} (hs : (box.s.get i).mem s) (he : box.e.mem e) (ht : (box.t.get i).mem t)
    (hx : xI.mem x) : (R.lo : ℝ) ≤ srF s e t x * srTick := by
  obtain ⟨-, -, hpos, hR⟩ := sr2IvA_cornerF h hs he ht hx
  exact hR.1.trans (mul_le_mul_of_nonneg_right (sr2F_ge_poly s e t x hpos) sr2IvA_T.le)

/-- `cornerAxis`: `(1 − W) F(e + z) ≥ 1` for every `W` below the returned coefficient. -/
theorem sr2IvA_cornerAxis {box : Box} {i : ℕ} {zI R : SrIval} (h : cornerAxis box i zI = some R)
    {s e t z W : ℝ} (hs : (box.s.get i).mem s) (he : box.e.mem e) (ht : (box.t.get i).mem t)
    (hz : zI.mem z) (hte : t = 2 * s - e) (he0 : 0 < e) (hW : W * srTick ≤ R.lo) :
    1 ≤ (1 - W) * srF s e t (e + z) := by
  simp only [cornerAxis, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨h0, h1⟩, q, hq, R', hR', rfl⟩ := h
  have hz0 : 0 ≤ z := sr2IvA_nonneg hz h0
  have hsz : 0 < s - e - z := sr2IvA_pos (mem_sub (mem_sub hs he) hz) h1
  obtain ⟨het, hqm⟩ := mem_div (mem_mul hz (mem_sub (mem_sub ht he) hz)) (mem_mul he ht) hq
  have hq1 := sr2IvA_mem_addI 1 hqm
  push_cast at hq1
  obtain ⟨hq1p, hR'm⟩ := mem_div hqm hq1 hR'
  have hte0 : 0 < t := by
    by_contra hc; push Not at hc; nlinarith
  have hv : 0 ≤ z * (t - e - z) / (e * t) :=
    div_nonneg (mul_nonneg hz0 (by rw [hte]; linarith)) het.le
  refine sr2Corner_axis s e t z W he0 hte hte0 hz0 hv ?_
  have := sr2IvA_le_hi hR'm (by simpa [lower] using hW)
  rwa [add_comm 1]

/-- `cornerEdge`: the mixed test at `x_i = x`, `x_j = e − x`. -/
theorem sr2IvA_cornerEdge {box : Box} {i j : ℕ} {WiI xI R : SrIval}
    (h : cornerEdge box i j WiI xI = some R) {si sj e ti tj Wi x Wj : ℝ}
    (he : box.e.mem e) (hti : (box.t.get i).mem ti) (htj : (box.t.get j).mem tj)
    (hWi : WiI.mem Wi) (hx : xI.mem x) (htei : ti = 2 * si - e) (htej : tj = 2 * sj - e)
    (he0 : 0 < e) (hWi1 : Wi ≤ 1) (hWj : Wj * srTick ≤ R.lo) (hWj1 : Wj ≤ 1) :
    1 ≤ (1 - Wi) * srF si e ti x + (1 - Wj) * srF sj e tj (e - x) := by
  simp only [cornerEdge, inv, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨h0, h1⟩, a, ha, b, hb, c, hc, q, hq, R', hR', rfl⟩ := h
  have hx0 : 0 < x := sr2IvA_pos hx h0
  have hxe : 0 < e - x := sr2IvA_pos (mem_sub he hx) h1
  have h1m := sr2IvA_mem_ofI 1
  obtain ⟨hti0, ham⟩ := mem_div h1m hti ha
  obtain ⟨htj0, hbm⟩ := mem_div h1m htj hb
  obtain ⟨-, hcm⟩ := mem_div h1m (mem_sub he hx) hc
  obtain ⟨-, hqm⟩ := mem_div hx htj hq
  have hnum := mem_sub (mem_mul hx (mem_add ham hbm)) (mem_mul (mem_mul hWi hx) (mem_add hcm ham))
  have hden := sr2IvA_mem_addI 1 hqm
  obtain ⟨-, hR'm⟩ := mem_div hnum hden hR'
  have hle := sr2IvA_le_hi hR'm (by simpa [lower] using hWj)
  push_cast at hle
  refine sr2Corner_mixed si sj e ti tj x Wi Wj he0 htei htej hti0 htj0 hx0 (by linarith) hWi1
    hWj1 ?_
  rwa [add_comm 1]

/-- The conclusion of `sr2Corner_basic`: (7) at every point above the two planes. -/
def Sr2IvACornerOK (s t W : Fin 3 → ℝ) (e X C D : ℝ) (a b : Fin 3) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → e ≤ x 0 + x 1 + x 2 →
    C * (x a - x b - X - D * (1 - x 1)) ≤ x 0 + x 1 + x 2 - e → 1 ≤ sr2Phi s t W e x

theorem sr2IvA_W_le {WI : SrIval} {W : ℝ} (h : WI.mem W) : W * srTick ≤ WI.hi := h.2

theorem sr2IvA_minLo_W {a : SrIval} {l : List SrIval} {W : ℝ} (h : (minLo a l).mem W)
    {J : SrIval} (hJ : J ∈ l) : W * srTick ≤ J.lo :=
  h.2.trans (by exact_mod_cast sr2IvA_minLo_le_mem a l hJ)

theorem sr2IvA_minLo_W_a {a : SrIval} {l : List SrIval} {W : ℝ} (h : (minLo a l).mem W) :
    W * srTick ≤ a.lo :=
  h.2.trans (by exact_mod_cast sr2IvA_minLo_le_a a l)

theorem sr2IvA_W_nonpos {l : List SrIval} {W : ℝ} (h : (minLo (ofI 0) l).mem W) : W ≤ 0 := by
  have := sr2IvA_minLo_W_a h
  simp [ofI] at this
  nlinarith [sr2IvA_T]

theorem sr2IvA_cut_mem : cutI.mem (724 / 1000 : ℝ) := by
  have := sr2IvA_mem_ofQ (a := 724) (b := 1000) (by decide)
  have e : ((724 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = 724 / 1000 := by norm_num
  rw [e] at this; exact this

/-- The cut test `1 ≤ (1 − W_i) F_i(.724)`. -/
theorem sr2IvA_cut {box : Box} {i : ℕ} {WI Fc : SrIval} (hF : cornerF box i cutI = some Fc)
    (hck : srTick ≤ (mul (isub 1 WI) Fc).lo) {s e t W : ℝ} (hs : (box.s.get i).mem s)
    (he : box.e.mem e) (ht : (box.t.get i).mem t) (hW : WI.mem W) (hW1 : W < 1) :
    1 ≤ (1 - W) * srF s e t (724 / 1000) := by
  obtain ⟨-, -, hpos, hR⟩ := sr2IvA_cornerF hF hs he ht sr2IvA_cut_mem
  have hm := mem_mul (sr2IvA_mem_isub 1 hW) hR
  have h1 := sr2IvA_one_le hm hck
  push_cast at h1
  have h2 := sr2F_ge_poly s e t (724 / 1000) hpos
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - W)]

/-! ### `tangentLine` -/

theorem sr2IvA_tlStep {alpha d U hI R : SrIval} {den : ℤ} (hden : 0 < den)
    (h : tlStep alpha d U hI den = some R) {x : ℝ} (hx : hI.mem x) (hx0 : 0 ≤ x) :
    ∃ y, 0 ≤ y ∧ R.mem y := by
  simp only [tlStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨q, -, rfl⟩ := h
  split_ifs
  · have h1 := sr2IvA_mem_divN hden (sr2IvA_mem_ofI 1)
    refine ⟨x + ((1 : ℤ) : ℝ) / den, ?_, mem_add hx h1⟩
    have : (0 : ℝ) < den := by exact_mod_cast hden
    positivity
  · exact ⟨x, hx0, hx⟩

theorem sr2IvA_tlLoop {alpha d U : SrIval} :
    ∀ (l : List ℤ) {hI R : SrIval}, (∀ den ∈ l, 0 < den) → tlLoop alpha d U hI l = some R →
      ∀ {x : ℝ}, hI.mem x → 0 ≤ x → ∃ y, 0 ≤ y ∧ R.mem y
  | [], hI, R, _, h, x, hx, hx0 => by
    simp only [tlLoop, Option.some.injEq] at h; subst h; exact ⟨x, hx0, hx⟩
  | den :: l, hI, R, hl, h, x, hx, hx0 => by
    simp only [tlLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨h', hs, hrest⟩ := h
    obtain ⟨y, hy0, hy⟩ := sr2IvA_tlStep (hl den (by simp)) hs hx hx0
    exact sr2IvA_tlLoop l (fun d hd => hl d (by simp [hd])) hrest hy hy0

/-- The computation trace of `tangentLine`. -/
theorem sr2IvA_tl_trace {cI UI dI gap alphaI CI DI : SrIval} {plus : Bool}
    (h : tangentLine cI UI dI gap alphaI plus = some (CI, DI)) :
    ∃ hI : SrIval, (∃ x, 0 ≤ x ∧ hI.mem x) ∧ (¬ 0 ≤ dI.lo → plus = false → hI = ofI 0) ∧
      ∃ dU q : SrIval, div dI UI = some dU ∧
        div (add dI (upper (mul (mul (mulInt 2 alphaI) (sq hI)) hI)))
          (lower (addI (mul (mulInt 3 alphaI) (sq hI)) 1)) = some q ∧
        CI = lower (mul cI (lower (addI (mul (mulInt 3 alphaI) (sq hI)) 1))) ∧
        DI = (if (decide (dI.hi < 0) && !plus) = true then dU else pt (max q.hi dU.hi)) := by
  have h0 : ∃ x, 0 ≤ x ∧ (ofI 0).mem x := ⟨0, le_rfl, by simpa using sr2IvA_mem_ofI 0⟩
  have hpt : ∀ m : ℤ, (∃ x, 0 ≤ x ∧ (pt (max 0 m)).mem x) := fun m =>
    ⟨_, div_nonneg (by exact_mod_cast le_max_left 0 m) sr2IvA_T.le, sr2IvA_mem_pt _⟩
  have hloop : ∀ R, tlLoop alphaI dI UI (ofI 0) [1, 2, 4, 8, 16, 32, 64, 128] = some R →
      ∃ x, 0 ≤ x ∧ R.mem x := fun R hR => by
    obtain ⟨x, hx0, hx⟩ := h0
    exact sr2IvA_tlLoop _ (by decide) hR hx hx0
  unfold tangentLine at h
  split_ifs at h with h1 h2 h3 h3
  all_goals simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨a, -, _, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, hpt _, fun h => absurd ‹0 ≤ dI.lo› h, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨hI, hl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨hI, hloop _ hl, fun _ h => by simp_all, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨_, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, h0, fun _ _ => rfl, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨a, -, _, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, hpt _, fun h => absurd ‹0 ≤ dI.lo› h, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨hI, hl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨hI, hloop _ hl, fun _ h => by simp_all, dU, q, hdU, hq, rfl, by simp [h1]⟩
  · obtain ⟨_, rfl, dU, hdU, q, hq, rfl, rfl⟩ := h
    exact ⟨_, h0, fun _ _ => rfl, dU, q, hdU, hq, rfl, by simp [h1]⟩

/-- The plane property `Y ≥ 0, Y ≥ c(F(u) − d) ⇒ Y ≥ C(u − D)` of (6). -/
def Sr2IvAPlane (c U α d C D : ℝ) : Prop :=
  ∀ Y u : ℝ, 0 ≤ Y → c * (sr2PlF U α u - d) ≤ Y → C * (u - D) ≤ Y

/-- **`tangentLine`** (cap.md §5 (6)): with `C = CI.lo/T` (`CI` is a point) the returned line
is a valid plane for some `D ∈ DI`, and `D = d/U` on the `dU` branch. -/
theorem sr2IvA_tangentLine {cI UI dI gap alphaI CI DI : SrIval} {plus : Bool}
    (h : tangentLine cI UI dI gap alphaI plus = some (CI, DI)) {c U α d : ℝ}
    (hc : cI.mem c) (hc0 : 0 < c) (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α)
    (hα0 : 0 ≤ α) (hd : dI.mem d) (hC0 : 0 < CI.lo) :
    CI.lo = CI.hi ∧ ∃ D, DI.mem D ∧ Sr2IvAPlane c U α d ((CI.lo : ℝ) / srTick) D ∧
      (dI.hi < 0 → plus = false → D = d / U) ∧ (0 ≤ dI.hi → 0 ≤ D) := by
  obtain ⟨hI, ⟨x, hx0, hx⟩, hz, dU, q, hdU, hq, rfl, rfl⟩ := sr2IvA_tl_trace h
  have hT := sr2IvA_T
  refine ⟨rfl, ?_⟩
  set X := addI (mul (mulInt 3 alphaI) (sq hI)) 1 with hXd
  set Y := mul (mul (mulInt 2 alphaI) (sq hI)) hI with hYd
  have hX : X.mem (3 * α * x ^ 2 + 1) := by
    have := sr2IvA_mem_addI 1 (mem_mul (mem_mulInt (n := 3) hα) (mem_sq hx))
    push_cast at this; exact this
  have hY : Y.mem (2 * α * x ^ 2 * x) := by
    have := mem_mul (mem_mul (mem_mulInt (n := 2) hα) (mem_sq hx)) hx
    push_cast at this; exact this
  set A := (X.lo : ℝ) / srTick with hA
  set B := (Y.hi : ℝ) / srTick with hB
  have hAm : (lower X).mem A := mem_lower
  have hBm : (upper Y).mem B := mem_upper
  have hAle : A ≤ 1 + 3 * α * x ^ 2 := by
    rw [hA, div_le_iff₀ hT]; linarith [hX.1]
  have hBge : 2 * α * x ^ 3 ≤ B := by
    rw [hB, le_div_iff₀ hT]; have := hY.2; nlinarith
  have hCm := mem_mul hc hAm
  set C := ((lower (mul cI (lower X))).lo : ℝ) / srTick with hC
  have hCle : C ≤ c * A := by
    rw [hC, div_le_iff₀ hT]; exact hCm.1
  have hCpos : 0 < C := div_pos (by exact_mod_cast hC0) hT
  have hApos : 0 < A := by
    by_contra hn; push Not at hn; nlinarith
  have hdUm := (mem_div hd hU hdU).2
  have hU0 : 0 < U := by linarith
  by_cases hcond : (decide (dI.hi < 0) && !plus) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hcond
    obtain ⟨hneg, hpl⟩ := hcond
    have hdneg : d < 0 := neg_of_hi_neg hd hneg
    have hlo : ¬ 0 ≤ dI.lo := by
      intro h0; have := sr2IvA_nonneg hd h0; linarith
    have hx00 : x = 0 := by
      rw [hz hlo hpl] at hx
      have h1 : x * srTick = 0 := by
        have a1 := hx.1; have a2 := hx.2; simp [ofI] at a1 a2; linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hT.ne'
    subst hx00
    refine ⟨d / U, by simpa [hpl, hneg] using hdUm, ?_, fun _ _ => rfl,
      fun h => absurd h (not_le.mpr hneg)⟩
    intro Yv u hY0 hYF
    refine sr2Pl_plane Yv u c d U α 0 A 0 C (d / U) hY0 hYF hc0 hU0 hα0 le_rfl hApos
      (by simpa using hAle) (by simp) ?_ le_rfl hCpos hCle
    have hA1 : A ≤ 1 := by simpa using hAle
    rw [add_zero, div_le_div_iff₀ hApos hU0]
    nlinarith [mul_le_mul_of_nonpos_left hA1 hdneg.le, mul_le_mul_of_nonpos_left hU1 hdneg.le]
  · have hqm := (mem_div (mem_add hd hBm) hAm hq).2
    refine ⟨((max q.hi dU.hi : ℤ) : ℝ) / srTick, by rw [if_neg hcond]; exact sr2IvA_mem_pt _, ?_, ?_, ?_⟩
    · intro Yv u hY0 hYF
      refine sr2Pl_plane Yv u c d U α x A B C _ hY0 hYF hc0 hU0 hα0 hx0 hApos hAle hBge ?_ ?_
        hCpos hCle
      · rw [le_div_iff₀ hT]
        exact hqm.2.trans (by exact_mod_cast le_max_left _ _)
      · rw [le_div_iff₀ hT]
        exact hdUm.2.trans (by exact_mod_cast le_max_right _ _)
    · intro hneg hpl; simp [hneg, hpl] at hcond
    · intro hdh
      have hdd : dI.mem ((dI.hi : ℝ) / srTick) := by
        refine ⟨?_, by rw [div_mul_cancel₀ _ hT.ne']⟩
        rw [div_mul_cancel₀ _ hT.ne']; exact_mod_cast (le_trans (by exact_mod_cast hd.1)
          (hd.2) : (dI.lo : ℝ) ≤ dI.hi)
      have h1 := (mem_div hdd hU hdU).2.2
      have h2 : 0 ≤ (dI.hi : ℝ) / srTick / U * srTick := by
        have : (0 : ℝ) ≤ dI.hi := by exact_mod_cast hdh
        positivity
      apply div_nonneg _ hT.le
      have : (dU.hi : ℝ) ≤ ((max q.hi dU.hi : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith

/-! ### Glue: from the vertex tests to (7) at every contact -/

theorem sr2IvA_mem_lo {I : SrIval} (h : I.lo = I.hi) : I.mem ((I.lo : ℝ) / srTick) := by
  obtain ⟨lo, hi⟩ := I
  simp only at h; subst h; exact sr2IvA_mem_pt lo

theorem sr2IvA_cornerAxis_pt {box : Box} {i : ℕ} {zI R : SrIval}
    (h : cornerAxis box i zI = some R) : R.lo = R.hi := by
  simp only [cornerAxis, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_left_eq_some, Option.some.injEq] at h
  obtain ⟨-, q, -, R', -, rfl⟩ := h
  rfl

/-- The contact form of (7) behind `Sr2CornerReal` (no clipping): every `x ≥ 0` with `x₁ < 1`,
`Y = Σx − e ≥ 0` and the angular bound of the sign satisfies (7). -/
def Sr2IvACore (s t W : Fin 3 → ℝ) (e X c U α d0 : ℝ) (plus : Bool) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → x 1 < 1 → e ≤ x 0 + x 1 + x 2 →
    c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
      (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e →
    1 ≤ sr2Phi s t W e x

/-- The basic two planes give the core, through the plane property of (6). -/
theorem sr2IvA_core_of_basic {s t W : Fin 3 → ℝ} {e X C D c U α dd : ℝ} {a b : Fin 3}
    (hOK : Sr2IvACornerOK s t W e X C D a b) (hpl : Sr2IvAPlane c U α dd C D) (hC0 : 0 < C)
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : x 1 < 1) (hY : e ≤ x 0 + x 1 + x 2)
    (hang : c * (sr2PlF U α ((x a - x b - X) / (1 - x 1)) - dd) ≤ x 0 + x 1 + x 2 - e) :
    1 ≤ sr2Phi s t W e x := by
  refine hOK x hx0 hY ?_
  have hq : 0 < 1 - x 1 := by linarith
  have hP := hpl _ _ (by linarith) hang
  set u := (x a - x b - X) / (1 - x 1) with hu
  have e1 : x a - x b - X - D * (1 - x 1) = (1 - x 1) * (u - D) := by
    rw [hu]; field_simp
  rw [e1]
  rcases le_total 0 (u - D) with h | h
  · have : C * ((1 - x 1) * (u - D)) ≤ C * (u - D) := by
      have := hx0 1
      nlinarith [mul_nonneg hC0.le h]
    linarith
  · nlinarith [mul_nonneg hC0.le hq.le]

theorem sr2IvA_W_one {WI : SrIval} {W : ℝ} (h : WI.mem W) (hh : WI.hi < srTick) : W < 1 :=
  sr2IvA_lt_one h hh

/-- The common tail of `corners`: the final `W < 1` checks and the cut tests. -/
theorem sr2IvA_tail {box : Box} {W0 W1 W2 : SrIval} {WI : V3}
    (h : (if (srTick ≤ W0.hi ∨ srTick ≤ W1.hi) ∨ srTick ≤ W2.hi then none
      else (cornerF box 0 cutI).bind fun Fc0 => (cornerF box 2 cutI).bind fun Fc2 =>
        if (mul (isub 1 W0) Fc0).lo < srTick ∨ (mul (isub 1 W2) Fc2).lo < srTick then none
        else some (⟨W0, W1, W2⟩ : V3)) = some WI) :
    WI = ⟨W0, W1, W2⟩ ∧ W0.hi < srTick ∧ W1.hi < srTick ∧ W2.hi < srTick ∧
      ∃ Fc0 Fc2, cornerF box 0 cutI = some Fc0 ∧ cornerF box 2 cutI = some Fc2 ∧
        srTick ≤ (mul (isub 1 W0) Fc0).lo ∧ srTick ≤ (mul (isub 1 W2) Fc2).lo := by
  rw [Option.ite_none_left_eq_some] at h
  obtain ⟨hw, h⟩ := h
  obtain ⟨Fc0, hF0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Fc2, hF2, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.ite_none_left_eq_some] at h
  obtain ⟨hc, h⟩ := h
  simp only [not_or, not_le, not_lt] at hw hc
  exact ⟨(Option.some.inj h).symm, hw.1.1, hw.1.2, hw.2, Fc0, Fc2, hF0, hF2, hc.1, hc.2⟩

/-- **`corners`, plus case** (`a = 0`, `b = 2`): coefficients `W` enclosed by the result with
`W < 1`, the two cut tests and the core of (7). -/
theorem sr2IvA_corners_plus {box : Box} {cI UI dI alphaI : SrIval} {WI : V3}
    (h : corners box cI UI dI true alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i)
    (hc : cI.mem c) (hc0 : 0 < c) (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α)
    (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000) ∧
      1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000) ∧
      Sr2IvACore s t W e Xb c U α d0 true := by
  have hT := sr2IvA_T
  simp only [corners, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, ite_true,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨CI, DI⟩, htl, hck, za, hza, Wa, hWa, W2e, hW2e, h⟩ := h
  simp only at hck h hza hW2e
  obtain ⟨⟨⟨⟨⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩, ck5⟩, ck6⟩, ck7⟩ := hck
  have hX1 : (mulInt 1 box.X).mem Xb := by simpa using mem_mulInt (n := 1) hX
  have hd1 : (mulInt 1 dI).mem d0 := by simpa using mem_mulInt (n := 1) hd
  obtain ⟨hCpt, D, hDm, hpl, -, -⟩ := sr2IvA_tangentLine htl hc hc0 hU hU1 hα hα0 hd1 ck2
  set C := (CI.lo : ℝ) / srTick with hCdef
  have hCm : CI.mem C := sr2IvA_mem_lo hCpt
  have he0 : 0 < e := sr2IvA_pos he ck1
  have hC0 : 0 < C := sr2IvA_pos hCm ck2
  have hC1 : C < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hCm) ck3; push_cast at this; linarith
  have hD1 : D < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hDm) ck4; push_cast at this; linarith
  have hD0 : -1 < D := by
    have := sr2IvA_pos (sr2IvA_mem_addI 1 hDm) ck5; push_cast at this; linarith
  have hTm : (add (mulInt 1 box.X) DI).mem (Xb + D) := mem_add hX1 hDm
  have hT1 : Xb + D < e := by have := sr2IvA_pos (mem_sub he hTm) ck6; linarith
  have hT0 : -e < Xb + D := by have := sr2IvA_pos (mem_add he hTm) ck7; linarith
  have hzam := (mem_div (mem_mul hCm (mem_sub he hTm)) (sr2IvA_mem_isub 1 hCm) hza).2
  push_cast at hzam
  have hWapt := sr2IvA_cornerAxis_pt hWa
  set W0 := (Wa.lo : ℝ) / srTick with hW0d
  have hW0m : Wa.mem W0 := sr2IvA_mem_lo hWapt
  have haxA := sr2IvA_cornerAxis (W := W0) hWa hs.1 he ht.1 hzam (hte 0) he0
    (by rw [hW0d, div_mul_cancel₀ _ hT.ne'])
  have hxm : (divN (add box.e (mulInt 1 (add (mulInt 1 box.X) DI))) 2).mem ((e + (Xb + D)) / 2) := by
    have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add he (mem_mulInt (n := 1) hTm))
    push_cast at this; simpa using this
  have hsplit2 : ∀ {W2 : ℝ}, W2 * srTick ≤ W2e.lo → W2 ≤ 1 → W0 ≤ 1 →
      1 ≤ (1 - W0) * srF (s 0) e (t 0) ((e + (Xb + D)) / 2) +
        (1 - W2) * srF (s 2) e (t 2) ((e - (Xb + D)) / 2) := by
    intro W2 h1 h2 h3
    have := sr2IvA_cornerEdge hW2e he ht.1 ht.2.2 hW0m hxm (hte 0) (hte 2) he0 h3 h1 h2
    have e1 : e - (e + (Xb + D)) / 2 = (e - (Xb + D)) / 2 := by ring
    rwa [e1] at this
  by_cases hBT : 0 < (sub (add (mulInt 1 box.X) DI) (mul DI box.e)).lo
  · rw [if_pos hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1e, hW1e, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, hw0, hw1, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    set W1 := ((minLo (ofI 0) [W1e]).lo : ℝ) / srTick with hW1d
    set W2 := ((minLo (ofI 0) [W2e]).lo : ℝ) / srTick with hW2d
    have hW1m : (minLo (ofI 0) [W1e]).mem W1 := sr2IvA_mem_lo rfl
    have hW2m : (minLo (ofI 0) [W2e]).mem W2 := sr2IvA_mem_lo rfl
    have l0 := sr2IvA_W_one hW0m hw0
    have l1 := sr2IvA_W_one hW1m hw1
    have l2 := sr2IvA_W_one hW2m hw2
    refine ⟨![W0, W1, W2], ⟨hW0m, hW1m, hW2m⟩, fun i => by fin_cases i <;> assumption,
      sr2IvA_cut hF0 hc0' hs.1 he ht.1 hW0m l0, sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have hBm := mem_sub hTm (mem_mul hDm he)
    have hB0 : 0 < Xb + D - D * e := sr2IvA_pos hBm hBT
    have hpm := (mem_div hBm (sr2IvA_mem_isub 1 hDm) hp).2
    push_cast at hpm
    have hOK : Sr2IvACornerOK s t ![W0, W1, W2] e Xb C D 0 2 := by
      intro x hx0 hY hpl'
      refine sr2Corner_basic s t ![W0, W1, W2] e Xb C D (a := 0) (b := 2) (by decide)
        (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
        hC0 hC1 hD0 hD1 hT0 hT1 haxA (sr2IvA_W_nonpos hW2m) (fun _ => sr2IvA_W_nonpos hW1m)
        (fun h => absurd h (not_le.mpr hB0)) (hsplit2 (sr2IvA_minLo_W hW2m (by simp))
          l2.le l0.le) (fun _ => ?_) (fun h => absurd h (not_le.mpr hB0)) x hx0 hY hpl'
      have := sr2IvA_cornerEdge (si := s 0) (sj := s 1) hW1e he ht.1 ht.2.1 hW0m hpm (hte 0)
        (hte 1) he0 l0.le (sr2IvA_minLo_W hW1m (by simp)) l1.le
      simpa using this
    intro x hx0 hx1 hY hang
    exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa using hang)
  · rw [if_neg hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hp0 : p.lo ≤ 0
    · rw [if_pos hp0] at h; simp at h
    rw [if_neg hp0] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1I, hW1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1e, hW1e, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, hw0, hw1, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    have hW1pt := sr2IvA_cornerAxis_pt hW1
    set W1 := (W1I.lo : ℝ) / srTick with hW1d
    set W2 := ((minLo (minLo (ofI 0) [W2e]) [W1e]).lo : ℝ) / srTick with hW2d
    have hW1m : W1I.mem W1 := sr2IvA_mem_lo hW1pt
    have hW2m : (minLo (minLo (ofI 0) [W2e]) [W1e]).mem W2 := sr2IvA_mem_lo rfl
    have l0 := sr2IvA_W_one hW0m hw0
    have l1 := sr2IvA_W_one hW1m hw1
    have l2 := sr2IvA_W_one hW2m hw2
    refine ⟨![W0, W1, W2], ⟨hW0m, hW1m, hW2m⟩, fun i => by fin_cases i <;> assumption,
      sr2IvA_cut hF0 hc0' hs.1 he ht.1 hW0m l0, sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have hW2a := sr2IvA_minLo_W_a hW2m
    have hW2b : W2 * srTick ≤ W2e.lo :=
      hW2a.trans (by exact_mod_cast sr2IvA_minLo_le_mem (ofI 0) [W2e] (by simp))
    have hW2c : W2 ≤ 0 := by
      have h' : (minLo (ofI 0) [W2e]).lo ≤ (ofI 0).lo := sr2IvA_minLo_le_a _ _
      have h'' : ((minLo (ofI 0) [W2e]).lo : ℝ) ≤ 0 := by
        have : ((minLo (ofI 0) [W2e]).lo : ℝ) ≤ ((ofI 0).lo : ℝ) := by exact_mod_cast h'
        simpa [ofI] using this
      nlinarith
    have hBm := mem_sub (mem_mul hDm he) hTm
    have hpm := (mem_div hBm (sr2IvA_mem_addI 1 hDm) hp).2
    push_cast at hpm
    have hp0' : 0 < (D * e - (Xb + D)) / (D + 1) := sr2IvA_pos hpm (by omega)
    have hB0 : Xb + D - D * e < 0 := by
      have := (div_pos_iff_of_pos_right (by linarith : (0:ℝ) < D + 1)).mp hp0'; linarith
    have hzm := (mem_div (mem_mul hCm hBm) (sr2IvA_mem_isub 1 (mem_mul hCm hDm)) hz).2
    push_cast at hzm
    have hax1n := sr2IvA_cornerAxis (W := W1) hW1 hs.2.1 he ht.2.1 hzm (hte 1) he0
      (by rw [hW1d, div_mul_cancel₀ _ hT.ne'])
    have hmixB := sr2IvA_cornerEdge (si := s 1) (sj := s 2) hW1e he ht.2.1 ht.2.2 hW1m
      (mem_sub he hpm) (hte 1) (hte 2) he0 l1.le (sr2IvA_minLo_W hW2m (by simp)) l2.le
    have hOK : Sr2IvACornerOK s t ![W0, W1, W2] e Xb C D 0 2 := by
      intro x hx0 hY hpl'
      refine sr2Corner_basic s t ![W0, W1, W2] e Xb C D (a := 0) (b := 2) (by decide)
        (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
        hC0 hC1 hD0 hD1 hT0 hT1 haxA hW2c (fun h => absurd h (not_lt.mpr hB0.le))
        (fun _ => hax1n) (hsplit2 hW2b l2.le l0.le) (fun h => absurd h (not_lt.mpr hB0.le))
        (fun _ => ?_) x hx0 hY hpl'
      have e1 : e - (e - (D * e - (Xb + D)) / (D + 1)) = (D * e - (Xb + D)) / (D + 1) := by
        ring
      rw [e1] at hmixB
      rw [add_comm 1 D]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    intro x hx0 hx1 hY hang
    exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa using hang)

end Sr2IvACorner

end Modular
end APSPResearch
