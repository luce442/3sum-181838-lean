/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvBAng of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvBPath
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part B: `angles` and `tangentLine` (ModSr2CapIvBAng)

* `sr2IvB_angles`: (5) data of `angles` in the shape of `sr2CS2_m/_I/_b` (box units `s 1 = 1`).
* `sr2IvB_tangentLine`: the hypotheses of `sr2Pl_plane`; `sr2IvB_tangentLine_plane`: (6) itself.
* `sr2IvB_tangentLine_c_pos`, `sr2IvB_corners_tl`, `sr2IvB_corners_c_pos`: `c > 0` from `corners`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBAng

/-- The common tail of `tangentLine` after the tangent point `h`. -/
def sr2IvB_tlTail (c U d alpha : SrIval) (plus : Bool) (h : SrIval) : Option (SrIval × SrIval) := do
  let a := lower (addI (mul (mulInt 3 alpha) (sq h)) 1)
  let b := upper (mul (mul (mulInt 2 alpha) (sq h)) h)
  let dU ← div d U
  let D := max (← div (add d b) a).hi dU.hi
  pure (lower (mul c a), if d.hi < 0 && !plus then dU else pt D)

/-- The tangent point of `tangentLine`. -/
def sr2IvB_tlPoint (c U d gap alpha : SrIval) (plus : Bool) : Option SrIval :=
  if 0 ≤ d.lo then do
      let q ← div (mulInt 3 (sub gap (mul c d))) (isub 1 c)
      let h1 := minLo (divN (add (mulInt 4 d) q) 7) [ofQ 75 100]
      pure (pt (max 0 h1.lo))
    else if plus then tlLoop alpha d U (ofI 0) [1, 2, 4, 8, 16, 32, 64, 128]
    else pure (ofI 0)

theorem sr2IvB_tangentLine_eq (c U d gap alpha : SrIval) (plus : Bool) :
    tangentLine c U d gap alpha plus =
      (sr2IvB_tlPoint c U d gap alpha plus).bind (sr2IvB_tlTail c U d alpha plus) := by
  unfold tangentLine sr2IvB_tlPoint sr2IvB_tlTail
  split_ifs <;> simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def,
    Option.bind_some]

theorem sr2IvB_tlStep {alpha d U h h' : SrIval} {den : ℤ} (hs : tlStep alpha d U h den = some h') :
    h' = h ∨ h' = add h (divN (ofI 1) den) := by
  unfold tlStep at hs
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hs
  obtain ⟨q, -, hq⟩ := hs
  split_ifs at hq
  · right; exact hq.symm
  · left; exact hq.symm

theorem sr2IvB_tlLoop {alpha d U : SrIval} : ∀ (l : List ℤ) (h0 h : SrIval),
    (∀ den ∈ l, 0 < den) → 0 ≤ h0.lo → h0.lo ≤ h0.hi → tlLoop alpha d U h0 l = some h →
    0 ≤ h.lo ∧ h.lo ≤ h.hi
  | [], h0, h, _, a, b, hl => by
    simp only [tlLoop, Option.some.injEq] at hl; subst hl; exact ⟨a, b⟩
  | i :: is, h0, h, hden, a, b, hl => by
    simp only [tlLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨h1, hs, hl⟩ := hl
    have hi : 0 < i := hden i (List.mem_cons_self ..)
    have h1p : 0 ≤ h1.lo ∧ h1.lo ≤ h1.hi := by
      rcases sr2IvB_tlStep hs with rfl | rfl
      · exact ⟨a, b⟩
      · have hm := sr2IvB_mem_divN hi (sr2IvB_mem_ofI 1)
        have hle : (divN (ofI 1) i).lo ≤ (divN (ofI 1) i).hi := by
          have := hm.1.trans hm.2; exact_mod_cast this
        have h0le : 0 ≤ (divN (ofI 1) i).lo := by
          simp only [divN, ofI, srFloorDiv]
          exact Int.ediv_nonneg (by simp [srTick]) hi.le
        simp only [add]; constructor <;> omega
    exact sr2IvB_tlLoop is h1 h (fun den hd => hden den (List.mem_cons_of_mem _ hd)) h1p.1 h1p.2 hl

theorem sr2IvB_tlPoint_ok {c U d gap alpha h : SrIval} {plus : Bool}
    (hp : sr2IvB_tlPoint c U d gap alpha plus = some h) :
    0 ≤ h.lo ∧ h.lo ≤ h.hi ∧ (d.lo < 0 → plus = false → h = ofI 0) := by
  unfold sr2IvB_tlPoint at hp
  split_ifs at hp with h1 h2
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact ⟨le_max_left _ _, le_rfl, fun h => absurd h (not_lt.mpr h1)⟩
  · obtain ⟨a, b⟩ := sr2IvB_tlLoop _ _ _ (by decide) (by simp [ofI]) (by simp [ofI]) hp
    exact ⟨a, b, fun _ hp' => absurd hp' (by simp [h2])⟩
  · simp only [Option.pure_def, Option.some.injEq] at hp
    subst hp
    exact ⟨by simp [ofI], by simp [ofI], fun _ _ => rfl⟩

theorem sr2IvB_mem_loVal' {I : SrIval} (h : I.lo ≤ I.hi) : I.mem I.loVal := by
  simp only [mem, loVal, div_mul_cancel₀ _ sr2IvB_T.ne', le_refl, true_and]
  exact_mod_cast h

theorem sr2IvB_tlTail_raw {c U d alpha : SrIval} {plus : Bool} {hI C D : SrIval}
    (ht : sr2IvB_tlTail c U d alpha plus hI = some (C, D)) :
    ∃ dU X : SrIval, div d U = some dU ∧
      div (add d (upper (mul (mul (mulInt 2 alpha) (sq hI)) hI)))
        (lower (addI (mul (mulInt 3 alpha) (sq hI)) 1)) = some X ∧
      C = lower (mul c (lower (addI (mul (mulInt 3 alpha) (sq hI)) 1))) ∧
      D = (if (decide (d.hi < 0) && !plus) = true then dU else pt (max X.hi dU.hi)) := by
  unfold sr2IvB_tlTail at ht
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at ht
  obtain ⟨dU, hdU, X, hX, hC, hD⟩ := ht
  exact ⟨dU, X, hdU, hX, hC.symm, hD.symm⟩

/-- **Soundness of `tangentLine`** (cap.md §5 (6)): the hypotheses of `sr2Pl_plane` with the
real `C = C.loVal` (a point) and a real `D ∈ D`, for every real `c ∈ c`, `U ∈ U` with `U ≥ 1`,
`d ∈ d`, `α ∈ alpha`. -/
theorem sr2IvB_tangentLine {c U d gap alpha : SrIval} {plus : Bool} {C D : SrIval}
    (h : tangentLine c U d gap alpha plus = some (C, D)) (cr Ur dr αr : ℝ) (hc : c.mem cr)
    (hU : U.mem Ur) (hU1 : 1 ≤ Ur) (hd : d.mem dr) (hα : alpha.mem αr) :
    C.lo = C.hi ∧ ∃ Dr, D.mem Dr ∧ ∃ hh A B : ℝ, 0 ≤ hh ∧ 0 < A ∧ A ≤ 1 + 3 * αr * hh ^ 2 ∧
      2 * αr * hh ^ 3 ≤ B ∧ (dr + B) / A ≤ Dr ∧ dr / Ur ≤ Dr ∧ C.loVal ≤ cr * A := by
  have hT := sr2IvB_T
  rw [sr2IvB_tangentLine_eq] at h
  obtain ⟨hI, hp, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h0, h1, hz⟩ := sr2IvB_tlPoint_ok hp
  obtain ⟨dU, X, hdU, hX, rfl, rfl⟩ := sr2IvB_tlTail_raw ht
  have hh : hI.mem hI.loVal := sr2IvB_mem_loVal' h1
  set hr := hI.loVal with hhr
  have hr0 : 0 ≤ hr := div_nonneg (by exact_mod_cast h0) hT.le
  set aI := lower (addI (mul (mulInt 3 alpha) (sq hI)) 1) with haI
  set A := aI.loVal with hAd
  have hAle : A ≤ 3 * αr * hr ^ 2 + 1 := by
    have := sr2IvB_mem_addI 1 (mem_mul (mem_mulInt (n := 3) hα) (mem_sq hh))
    push_cast at this
    exact sr2IvB_lower_le this
  set bI := upper (mul (mul (mulInt 2 alpha) (sq hI)) hI) with hbI
  set B := bI.loVal with hBd
  have hBge : 2 * αr * hr ^ 3 ≤ B := by
    have := sr2IvB_upper_ge (mem_mul (mem_mul (mem_mulInt (n := 2) hα) (mem_sq hh)) hh)
    push_cast at this
    have e : 2 * αr * hr ^ 2 * hr = 2 * αr * hr ^ 3 := by ring
    rw [e] at this; exact this
  have hA : aI.mem A := sr2IvB_lower_mem _
  have hB : bI.mem B := sr2IvB_mem_loVal rfl
  obtain ⟨hA0, hX'⟩ := mem_div (mem_add hd hB) hA hX
  obtain ⟨-, hdU'⟩ := mem_div hd hU hdU
  have hCle : (lower (mul c aI)).loVal ≤ cr * A := sr2IvB_lower_le (mem_mul hc hA)
  refine ⟨rfl, ?_⟩
  split_ifs with hcase
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcase
    have hdneg : dr < 0 := neg_of_hi_neg hd hcase.1
    have hdlo : d.lo < 0 := by
      have := hd.1.trans hd.2
      have : (d.lo : ℝ) < 0 := by
        have h2 : (d.hi : ℝ) < 0 := by exact_mod_cast hcase.1
        linarith
      exact_mod_cast this
    have hI0 := hz hdlo hcase.2
    have hr00 : hr = 0 := by rw [hhr, hI0]; simp [loVal, ofI]
    refine ⟨dr / Ur, hdU', 0, A, 0, le_rfl, hA0, ?_, by simp, ?_, le_rfl, hCle⟩
    · rw [hr00] at hAle; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add] at hAle ⊢; linarith
    · rw [hr00] at hAle
      have hA1 : A ≤ 1 := by simpa using hAle
      rw [add_zero, div_le_div_iff₀ hA0 (by linarith)]
      nlinarith
  · refine ⟨(pt (max X.hi dU.hi)).loVal, sr2IvB_mem_loVal rfl, hr, A, B, hr0, hA0, by linarith,
      hBge, ?_, ?_, hCle⟩
    · have h1 : (X.hi : ℝ) ≤ (max X.hi dU.hi : ℤ) := by exact_mod_cast le_max_left _ _
      refine sr2IvB_le_of_tick hX'.2 ?_
      rw [sr2IvB_loVal_mul]; exact h1
    · have h1 : (dU.hi : ℝ) ≤ (max X.hi dU.hi : ℤ) := by exact_mod_cast le_max_right _ _
      refine sr2IvB_le_of_tick hdU'.2 ?_
      rw [sr2IvB_loVal_mul]; exact h1

/-- `C > 0` forces `c > 0` (the plane coefficient `C = lower(c·A)` with `A > 0`). -/
theorem sr2IvB_tangentLine_c_pos {c U d gap alpha : SrIval} {plus : Bool} {C D : SrIval}
    (h : tangentLine c U d gap alpha plus = some (C, D)) (hC : 0 < C.lo) (cr : ℝ)
    (hc : c.mem cr) : 0 < cr := by
  rw [sr2IvB_tangentLine_eq] at h
  obtain ⟨hI, -, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dU, X, -, hX, rfl, -⟩ := sr2IvB_tlTail_raw ht
  set aI := lower (addI (mul (mulInt 3 alpha) (sq hI)) 1)
  have hA : aI.mem aI.loVal := sr2IvB_lower_mem _
  have hA0 : 0 < aI.loVal := by
    by_cases hpos : 0 < aI.lo
    · exact div_pos (by exact_mod_cast hpos) sr2IvB_T
    · simp [SrIval.div, hpos] at hX
  have h1 := sr2IvB_lower_le (mem_mul hc hA)
  have h2 : 0 < (lower (mul c aI)).loVal := div_pos (by exact_mod_cast hC) sr2IvB_T
  by_contra hn; push Not at hn
  nlinarith

/-- **The plane (6)** from a passing `tangentLine` (with `C > 0` as checked by `corners`). -/
theorem sr2IvB_tangentLine_plane {c U d gap alpha : SrIval} {plus : Bool} {C D : SrIval}
    (h : tangentLine c U d gap alpha plus = some (C, D)) (cr Ur dr αr : ℝ) (hc : c.mem cr)
    (hU : U.mem Ur) (hU1 : 1 ≤ Ur) (hd : d.mem dr) (hα : alpha.mem αr) (hα0 : 0 ≤ αr)
    (hC : 0 < C.lo) :
    0 < cr ∧ ∃ Dr, D.mem Dr ∧ ∀ Y u : ℝ, 0 ≤ Y → cr * (sr2PlF Ur αr u - dr) ≤ Y →
      C.loVal * (u - Dr) ≤ Y := by
  have hcr := sr2IvB_tangentLine_c_pos h hC cr hc
  obtain ⟨-, Dr, hDr, hh, A, B, hh0, hA0, hA, hB, hD1, hD2, hCA⟩ :=
    sr2IvB_tangentLine h cr Ur dr αr hc hU hU1 hd hα
  refine ⟨hcr, Dr, hDr, fun Y u hY hYF => ?_⟩
  exact sr2Pl_plane Y u cr dr Ur αr hh A B C.loVal Dr hY hYF hcr (by linarith) hα0 hh0 hA0 hA hB
    hD1 hD2 (div_pos (by exact_mod_cast hC) sr2IvB_T) hCA

theorem sr2IvB_sqrt_le {I K : SrIval} (h : SrIval.sqrt I = some K) : I.lo ≤ I.hi := by
  unfold SrIval.sqrt at h
  split_ifs at h with hh
  exact hh.2

/-- The interval content of `angles` from the `set_angles` constants: `factor ≥ 1/I` and
`lowerB ≤ 2I₊/π` (`I₊ = I` without `sum_clip`). -/
theorem sr2IvB_angles_core {p : Path} {f c ratio : SrIval}
    (h : p.angles f = some (c, ratio)) (I Ip : ℝ) (hI0 : 0 < I) (hI1 : I ≤ 1) (hIp0 : 0 < Ip)
    (hIp1 : Ip ≤ 1) (hlbpt : p.lowerB.lo = p.lowerB.hi)
    (hlbI : p.lowerB.loVal ≤ 2 * Ip / Real.pi) (hfpt : p.factor.lo = p.factor.hi)
    (hfI : 1 / I ≤ p.factor.loVal) :
    0 < f.loVal ∧ f.loVal ≤ 1 ∧ c.lo = c.hi ∧
    c.loVal ≤ Real.sqrt f.loVal * (2 * Ip / Real.pi * (1 + f.loVal / 6)) ∧ ratio.lo = ratio.hi ∧
    1 / (2 * Ip / Real.pi * (1 + f.loVal / 6) * I) ≤ ratio.loVal ∧ 1 ≤ ratio.loVal := by
  have hT := sr2IvB_T
  unfold Path.angles at h
  generalize (if 13 * srTick / 100 < p.box.X.lo then ofQ 210 1000 else ofQ 291 1000) = L at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  split_ifs at h with hc
  simp only [not_or, not_not] at hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rf, hrf, R, hR, rfl, rfl⟩ := h
  have hf : f.mem f.loVal := sr2IvB_mem_loVal' (sr2IvB_sqrt_le hrf)
  set fv := f.loVal with hfv
  have hfv0 : 0 < fv := pos_of_lo_pos hf hc.1
  have hfv1 : fv ≤ 1 := by
    have h1 : (f.lo : ℝ) ≤ srTick := by exact_mod_cast hc.2
    have e := sr2IvB_loVal_mul f
    rw [← hfv] at e
    by_contra hcon; push Not at hcon; nlinarith
  have hrf' := (mem_sqrt hf hrf).2
  have hlb : p.lowerB.mem p.lowerB.loVal := sr2IvB_mem_loVal hlbpt
  have hfa : (addI (divN f 6) 1).mem (fv / 6 + 1) := by
    have := sr2IvB_mem_addI 1 (sr2IvB_mem_divN (b := 6) (by norm_num) hf)
    push_cast at this; exact this
  set bI := lower (mul p.lowerB (addI (divN f 6) 1)) with hbI
  set bv := bI.loVal with hbv
  have hbvle : bv ≤ p.lowerB.loVal * (fv / 6 + 1) := sr2IvB_lower_le (mem_mul hlb hfa)
  obtain ⟨hbv0, hR'⟩ := mem_div (sr2IvB_mem_loVal hfpt) (sr2IvB_lower_mem _) hR
  have hratio : p.factor.loVal / bv ≤ (upper R).loVal := sr2IvB_upper_ge hR'
  set bR := 2 * Ip / Real.pi * (1 + fv / 6) with hbR
  have hbvR : bv ≤ bR := by
    have : p.lowerB.loVal * (fv / 6 + 1) ≤ 2 * Ip / Real.pi * (1 + fv / 6) := by
      rw [show fv / 6 + 1 = 1 + fv / 6 by ring]
      exact mul_le_mul_of_nonneg_right hlbI (by linarith)
    linarith
  have hbR0 : 0 < bR := by positivity
  have hcle : (minLo (mul rf bI) [L]).loVal ≤ Real.sqrt fv * bv := by
    have h1 := sr2IvB_minLo_le_a (mul rf bI) [L]
    have h2 := (mem_mul hrf' (sr2IvB_lower_mem (mul p.lowerB (addI (divN f 6) 1)))).1
    have h3 : ((minLo (mul rf bI) [L]).lo : ℝ) ≤ (mul rf bI).lo := by exact_mod_cast h1
    simp only [loVal]
    rw [div_le_iff₀ hT]; linarith
  have hUb : 1 / (bR * I) ≤ (upper R).loVal := by
    have h1 : 1 / (bR * I) ≤ 1 / (bv * I) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hbvR hI0.le)
    have h2 : 1 / (bv * I) ≤ p.factor.loVal / bv := by
      rw [show 1 / (bv * I) = (1 / I) / bv by field_simp]
      exact div_le_div_of_nonneg_right hfI hbv0.le
    linarith
  refine ⟨hfv0, hfv1, rfl, ?_, rfl, hUb, ?_⟩
  · exact hcle.trans (mul_le_mul_of_nonneg_left hbvR (Real.sqrt_nonneg _))
  · have hbI1 : bR * I ≤ 1 := by
      have hpi := Real.pi_gt_three
      have hI2 : Ip * I ≤ 1 := by nlinarith
      have : bR * I = 2 * (Ip * I) * (1 + fv / 6) / Real.pi := by rw [hbR]; ring
      rw [this, div_le_one Real.pi_pos]
      nlinarith
    have : 1 ≤ 1 / (bR * I) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

/-- **Soundness of `angles`** (cap.md §4 (5), box units `s 1 = 1`), in the shape of
`sr2CS2_m`, `sr2CS2_I`, `sr2CS2_b` (ModSr2CapSound2Seven): with `f = f.loVal`,
`m = min(s₀, s₂) − .724 s₁`, `I = √(1 − s₁²/(4m²))`, `b = (2I/π)(1 + f/6)`:
`s₁ < 2m`, `0 < f ≤ 1`, `c ≤ √f·b`, `1/(bI) ≤ U = ratio`, `1 ≤ U`, `0 ≤ α ≤ I²/6`
(`c`, `ratio`, `α` points). Positivity of `c` comes from `corners` (`sr2IvB_corners_c_pos`). -/
theorem sr2IvB_angles {p : Path} {f c ratio : SrIval}
    (hsa : setAngles p.box = some (p.factor, p.lowerB, p.alpha))
    (h : p.angles f = some (c, ratio)) (s : Fin 3 → ℝ) (hs0 : p.box.s0.mem (s 0))
    (hs2 : p.box.s2.mem (s 2)) (hs1 : s 1 = 1) :
    s 1 < 2 * (min (s 0) (s 2) - 724 / 1000 * s 1) ∧ 0 < f.loVal ∧ f.loVal ≤ 1 ∧
    c.lo = c.hi ∧
    c.loVal ≤ Real.sqrt f.loVal * (2 * Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) -
      724 / 1000 * s 1) ^ 2)) / Real.pi * (1 + f.loVal / 6)) ∧
    ratio.lo = ratio.hi ∧
    1 / (2 * Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 724 / 1000 * s 1) ^ 2)) /
      Real.pi * (1 + f.loVal / 6) *
      Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 724 / 1000 * s 1) ^ 2))) ≤ ratio.loVal ∧
    1 ≤ ratio.loVal ∧
    p.alpha.lo = p.alpha.hi ∧ 0 ≤ p.alpha.loVal ∧
    p.alpha.loVal ≤ Real.sqrt (1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 724 / 1000 * s 1) ^ 2)) ^ 2 / 6 := by
  have hT := sr2IvB_T
  set m := min (s 0) (s 2) - 724 / 1000 * s 1 with hmd
  have hm : min (s 0) (s 2) - 724 / 1000 ≤ m := by rw [hmd, hs1]; linarith
  obtain ⟨hm2, hI0, hI1, hapt, ha0, haI, hlbpt, hlbI, hfpt, hfI⟩ :=
    sr2IvB_setAngles hsa (s 0) (s 2) hs0 hs2 m hm
  have hIe : Real.sqrt (1 - s 1 ^ 2 / (4 * m ^ 2)) = Real.sqrt (1 - 1 / (4 * m ^ 2)) := by
    rw [hs1]; norm_num
  rw [hIe]
  set I := Real.sqrt (1 - 1 / (4 * m ^ 2)) with hId
  obtain ⟨hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1⟩ :=
    sr2IvB_angles_core h I I hI0 hI1 hI0 hI1 hlbpt hlbI hfpt hfI
  exact ⟨by rw [hs1]; linarith, hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1, hapt, ha0, haI⟩

/-- A passing `corners` call runs `tangentLine` with a positive `C`. -/
theorem sr2IvB_corners_tl {box : Box} {c U d alpha : SrIval} {plus : Bool} {W : V3}
    (h : corners box c U d plus alpha = some W) :
    ∃ C D, tangentLine c U (mulInt (if plus then 1 else -1) d)
      (sub box.e (mulInt (if plus then 1 else -1) box.X)) alpha plus = some (C, D) ∧ 0 < C.lo := by
  unfold corners at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨C, D⟩, hCD, h⟩ := h
  refine ⟨C, D, hCD, ?_⟩
  by_contra hC
  simp only [hC, decide_false, Bool.and_false, Bool.false_and, Bool.not_false,
    ↓reduceIte] at h
  simp at h

/-- **`c > 0`** at a leaf: a passing `corners` call forces every real `c ∈ c` to be positive. -/
theorem sr2IvB_corners_c_pos {box : Box} {c U d alpha : SrIval} {plus : Bool} {W : V3}
    (h : corners box c U d plus alpha = some W) (cr : ℝ) (hc : c.mem cr) : 0 < cr := by
  obtain ⟨C, D, hCD, hC⟩ := sr2IvB_corners_tl h
  exact sr2IvB_tangentLine_c_pos hCD hC cr hc

end Sr2IvBAng

end Modular
end APSPResearch
