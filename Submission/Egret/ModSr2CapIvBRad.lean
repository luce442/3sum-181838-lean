/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvBRad of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvBHor
import Submission.Egret.ModSr2Radial
set_option maxHeartbeats 1800000

/-!
# STATUS (the cap checker interval soundness, part B: IvB) — read this first

All six IvB files build with `lake build`, contain no sorry, axiom or native_decide, and use only
propext, Classical.choice and Quot.sound. The chain is
`ModSr2CapIvBBase → Tan`, `Base → Path (+ ModSr2CapIvADual) → Ang, Hor → Rad`.

**Proved (checker routine ⇒ real hypotheses at every point of the box).**
* `region`: `sr2IvB_region` (real vertices `sr2IvRegion`; `sr2V` points of `sr2Sector_cover`).
* `tangent`: `sr2IvB_tangent` (new `B = B + δ > 0`, `ω > 0`, new `C ≥ C + a²R + b₁²h`,
  vertices `x/ω`); `sr2IvHull_scale` moves hulls.
* `mkPath`: `sr2IvB_mkPath_basic`, `_HP`, `_verts` (`sr2IvA_vertMem` form), `_vminus`,
  `_vplus` (vertex tests of `sr2Perp_minus/plus` at every hull point), `_pos` (`u > 0`, `N > 0`
  on `[left, right]`); `setAngles`: `sr2IvB_setAngles`.
* `angles`: `sr2IvB_angles` (shape of `sr2CS2_m/_I/_b`, `s 1 = 1`); `c > 0` from
  `sr2IvB_corners_c_pos`.
* `tangentLine`: `sr2IvB_tangentLine` (hypotheses of `sr2Pl_plane`, needs `U ≥ 1`),
  `sr2IvB_tangentLine_plane` ((6) itself), `sr2IvB_corners_tl`.
* `horizontal`: `sr2IvB_horizontal` (the `hf` of `sr2Bound4_z`, `b₂ = sr2IvB_hb`),
  `sr2IvB_horizontal_aux` (guide).
* `boosted`: `sr2IvB_boosted` (`f' ≤ z²`, `credit ≤ t` from (9), (10) and the basic bound);
  scalar cores `sr2IvB_rad_core`, `sr2IvB_rad_credit`.

**Remaining.** Nothing in this item. The composition (CapSound2) has to instantiate the
real quantities and chain the lemmas. In particular it has to supply (9) and (10) via
`sr2Rad_eq9`, `sr2Rad_support_scaled` and `sr2Rad_r0_le`, and the basic bound via
`sr2Bound4_Q` retaining `t`.

**Pitfalls.**
* In large contexts `nlinarith` times out (heartbeats). Use targeted `mul_le_mul…` steps.
* `simp … Option.bind_eq_some_iff` on `boosted` exceeds the simp step limit. Unfold with
  `simp only [Path.boosted, hlim, hf, Option.bind_eq_bind, Option.bind_some]`, then use `split`
  and `Option.bind_eq_some_iff.mp` step by step.
* `tangentLine` is not `rfl`-equal to its split form (bind associativity). Use
  `sr2IvB_tangentLine_eq`, which is proved by `simp only [Option.bind_assoc]`.
* `SrIval.sq` and `_root_.sq` clash under `open SrIval`.
-/

/-!
# the cap checker interval soundness, part B: `boosted` (radial credit, ModSr2CapIvBRad)

`sr2IvB_boosted`: radial.md (9)–(11). Given the main zero data of radial.md in normalized
scalars ((9): `Da = zr`, `Dt = (uz − r)r`, `0 < r ≤ uz`, `0 < z ≤ 1`; (10):
`U₀z − Dt/r ≤ r₀ ≤ U₀Z`; the basic bound `u f/D + b₂ t ≤ a` of (4) retaining `t`, with
`f = f.loVal` from `horizontal` and the checker's `b₂`), a passing `boosted` returns `(f', credit)`
with `f' ≤ z²` and `credit ≤ t`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBRad

/-- Common scalar consequences of (9), (10) and the basic bound. -/
theorem sr2IvB_rad_core {D u U0 Z f z r a t r0 b2 : ℝ} (hD : 0 < D) (hu : 0 < u) (_hU0 : 0 < U0)
    (hf : 0 < f) (hz0 : 0 < z) (hr0 : 0 < r) (hruz : r ≤ u * z)
    (h9a : D * a = z * r) (h9t : D * t = (u * z - r) * r) (h10l : U0 * z - D * t / r ≤ r0)
    (h10r : r0 ≤ U0 * Z) (hbasic : u * f / D + b2 * t ≤ a) (hb2 : 0 ≤ b2) :
    0 ≤ t ∧ f ≤ z ^ 2 ∧ U0 * (z - Z) * (D * a) ≤ z * (D * t) ∧
    u * f + D * b2 * t ≤ D * a ∧ 0 < z - b2 * U0 * (z - Z) := by
  have ht0 : 0 ≤ t := by
    have : 0 ≤ D * t := by rw [h9t]; exact mul_nonneg (by linarith) hr0.le
    exact (mul_nonneg_iff_of_pos_left hD).mp this
  have hDa : u * f + D * b2 * t ≤ D * a := by
    have := mul_le_mul_of_nonneg_left hbasic hD.le
    rw [mul_add, mul_div_cancel₀ _ hD.ne'] at this; linarith
  have ha0 : 0 < D * a := by nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0, mul_pos hu hf]
  have hzf : f ≤ z ^ 2 := by
    have h1 : D * a ≤ u * z ^ 2 := by rw [h9a]; nlinarith
    nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0]
  have hDtr : D * t / r = u * z - r := by rw [h9t]; field_simp
  have htz : U0 * (z - Z) * (D * a) ≤ z * (D * t) := by
    rw [h9a, h9t]
    have : U0 * (z - Z) ≤ u * z - r := by rw [hDtr] at h10l; linarith
    nlinarith
  have hX2 : u * f * z ≤ D * a * (z - b2 * U0 * (z - Z)) := by
    have : b2 * U0 * (z - Z) * (D * a) ≤ b2 * (z * (D * t)) := by
      have := mul_le_mul_of_nonneg_left htz hb2; nlinarith
    nlinarith
  have hX2pos : 0 < z - b2 * U0 * (z - Z) := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_pos (mul_pos hu hf) hz0, mul_nonpos_of_nonneg_of_nonpos ha0.le hc]
  exact ⟨ht0, hzf, htz, hDa, hX2pos⟩

/-- The credit bound (11) for any `0 ≤ T' ≤ 1 − Z/z`, `b' ≤ b₂U₀` (multiplied form). -/
theorem sr2IvB_rad_credit {D u umin U0 Z f z r a t r0 b2 T' b' : ℝ} (hD : 0 < D) (hu : 0 < u)
    (hU0 : 0 < U0) (hf : 0 < f) (hz0 : 0 < z) (hr0 : 0 < r) (hruz : r ≤ u * z)
    (h9a : D * a = z * r) (h9t : D * t = (u * z - r) * r) (h10l : U0 * z - D * t / r ≤ r0)
    (h10r : r0 ≤ U0 * Z) (hbasic : u * f / D + b2 * t ≤ a) (hb2 : 0 ≤ b2) (humin : umin ≤ u)
    (hT0 : 0 ≤ T') (hTz : T' * z ≤ z - Z) (hb' : b' ≤ b2 * U0) :
    U0 * T' * umin * f ≤ D * t * (1 - b' * T') := by
  obtain ⟨ht0, -, htz, hDa, -⟩ :=
    sr2IvB_rad_core hD hu hU0 hf hz0 hr0 hruz h9a h9t h10l h10r hbasic hb2
  have ha0 : 0 ≤ D * a := by nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0, mul_pos hu hf]
  have hDtT : U0 * T' * (D * a) ≤ D * t := by
    have h1 : z * (U0 * T' * (D * a)) ≤ z * (D * t) := by
      calc z * (U0 * T' * (D * a)) = (T' * z) * (U0 * (D * a)) := by ring
        _ ≤ (z - Z) * (U0 * (D * a)) := mul_le_mul_of_nonneg_right hTz (mul_nonneg hU0.le ha0)
        _ = U0 * (z - Z) * (D * a) := by ring
        _ ≤ z * (D * t) := htz
    exact le_of_mul_le_mul_left h1 hz0
  have h1 : U0 * T' * (u * f + D * b2 * t) ≤ U0 * T' * (D * a) :=
    mul_le_mul_of_nonneg_left hDa (mul_nonneg hU0.le hT0)
  have h2 : D * t * (b' * T') ≤ D * t * (b2 * U0 * T') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' hT0) (mul_nonneg hD.le ht0)
  have h3 : (U0 * T' * f) * umin ≤ (U0 * T' * f) * u :=
    mul_le_mul_of_nonneg_left humin (mul_nonneg (mul_nonneg hU0.le hT0) hf.le)
  nlinarith

theorem sr2IvB_hb_eq (p : Path) (gamma : SrIval) :
    posMaxL [sub (mul gamma p.H.i0) p.P.i0, sub (mul gamma p.H.i1) p.P.i1,
      sub (mul gamma p.H.i2) p.P.i2] = sr2IvB_hb p gamma := by
  simp only [sr2IvB_hb, posMaxL, sub, neg, List.foldl_cons, List.foldl_nil, neg_sub]

/-- The rates at the two ends of a passing main `horizontal`. -/
theorem sr2IvB_horizontal_rates {p : Path} {lo hi gamma f : SrIval} (haux : p.aux = none)
    (h : p.horizontal [lo, hi] gamma = some f) :
    0 < (p.rate lo).lo ∧ 0 < (p.rate hi).lo ∧ f.lo = f.hi := by
  rw [sr2IvB_horizontal_eq _ _ _ haux] at h
  obtain ⟨ls, hls, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hls
  obtain ⟨l1, hl1, _, ⟨l2, hl2, _, rfl, rfl⟩, rfl⟩ := hls
  have pos : ∀ {V l : SrIval}, sr2IvB_loss p (sr2IvB_hb p gamma) gamma V = some l →
      0 < (p.rate V).lo := by
    intro V l hl
    unfold sr2IvB_loss at hl
    by_contra hc
    simp [SrIval.div, hc] at hl
  refine ⟨pos hl1, pos hl2, ?_⟩
  rw [← Option.some.inj hf]; rfl

theorem sr2IvB_affine_min {a b v w c m : ℝ} (ha : m ≤ a + b * v) (hb : m ≤ a + b * w)
    (hc0 : v ≤ c) (hc1 : c ≤ w) : m ≤ a + b * c := by
  rcases le_total 0 b with h | h
  · nlinarith
  · nlinarith

/-- **Soundness of `boosted`** (radial.md (9)–(11)). -/
theorem sr2IvB_boosted {p g : Path} {lI hI gamma limit f f' cr : SrIval} (haux : p.aux = none)
    (hlim : g.aux = some limit) (hf : p.horizontal [lI, hI] gamma = some f)
    (h : p.boosted g [lI, hI] gamma = some (f', cr))
    (u0 lam : ℝ) (hu0 : p.step.mem u0) (hlam : p.slope.mem lam)
    (U0 Z D : ℝ) (hU0 : g.step.mem U0) (hU0lo : 0 ≤ g.step.lo) (hU0p : 0 < U0)
    (hZ : limit.mem Z) (hZ0 : 0 < Z) (hL : p.box.L.mem D) (hD : 0 < D)
    (w1 w2 v : ℝ) (hw1 : lI.mem w1) (hw2 : hI.mem w2) (hv1 : w1 ≤ v) (hv2 : v ≤ w2)
    (z r a t r0 : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (hr0 : 0 < r) (hruz : r ≤ (u0 + lam * v) * z)
    (h9a : D * a = z * r) (h9t : D * t = ((u0 + lam * v) * z - r) * r)
    (h10l : U0 * z - D * t / r ≤ r0) (h10r : r0 ≤ U0 * Z)
    (hbasic : (u0 + lam * v) * f.loVal / D + (sr2IvB_hb p gamma).loVal * t ≤ a) :
    f'.loVal ≤ z ^ 2 ∧ cr.loVal ≤ t := by
  have hT := sr2IvB_T
  obtain ⟨hr1, hr2, hfpt⟩ := sr2IvB_horizontal_rates haux hf
  set b2 := (sr2IvB_hb p gamma).loVal with hb2d
  have hb2 : 0 ≤ b2 := sr2IvB_posMaxL_nonneg _
  set u := u0 + lam * v with hud
  -- rates and `u`
  have hR1 := mem_add hu0 (mem_mul hw1 hlam)
  have hR2 := mem_add hu0 (mem_mul hw2 hlam)
  have e1 : u0 + w1 * lam = u0 + lam * w1 := by ring
  have e2 : u0 + w2 * lam = u0 + lam * w2 := by ring
  rw [e1] at hR1; rw [e2] at hR2
  have hu1 := pos_of_lo_pos hR1 hr1
  have hu2 := pos_of_lo_pos hR2 hr2
  have hu : 0 < u := sr2IvB_affine_pos hu1 hu2 hv1 hv2
  have ht0 : 0 ≤ t := by
    have : 0 ≤ D * t := by rw [h9t]; exact mul_nonneg (by linarith) hr0.le
    exact (mul_nonneg_iff_of_pos_left hD).mp this
  have hfm : f.mem f.loVal := sr2IvB_mem_loVal hfpt
  set fv := f.loVal with hfv
  -- unfold `boosted`
  simp only [Path.boosted, hlim, hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  rw [sr2IvB_hb_eq] at h
  simp only [List.map_cons, List.map_nil, List.headD_cons, List.foldl_cons, List.foldl_nil,
    min_self, max_self] at h
  split at h
  · -- no boost
    rename_i c1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨?_, by simp [loVal, ofI]; exact ht0⟩
    rcases le_or_gt fv 0 with hf0 | hf0
    · exact hf0.trans (sq_nonneg z)
    · exact (sr2IvB_rad_core hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r hbasic hb2).2.1
  rename_i c1
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at c1
  -- `Z < √f`
  have hZ2 : Z ^ 2 < fv := by
    have h1 := (mem_sq hZ).2
    have h2 : ((sq limit).hi : ℝ) < f.lo := by exact_mod_cast c1.1
    have h3 := sr2IvB_loVal_mul f
    rw [← hfv] at h3
    have h4 : (Z ^ 2) * (srTick : ℝ) < fv * srTick := by
      rw [h3]; exact lt_of_le_of_lt h1 h2
    exact lt_of_mul_lt_mul_right h4 hT.le
  have hf0 : 0 < fv := lt_of_le_of_lt (sq_nonneg Z) hZ2
  have hZf : Z < Real.sqrt fv := by
    rw [Real.lt_sqrt hZ0.le]; exact hZ2
  obtain ⟨rt, hrt, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  have hrt' := (mem_sqrt hfm hrt).2
  have hroot : (lower rt).loVal ≤ Real.sqrt fv := sr2IvB_lower_le hrt'
  -- `u_max`
  set hi := max (p.rate lI).hi (p.rate hI).hi with hhi
  set umax := (pt hi).loVal with humaxd
  have humax : u ≤ umax := by
    have a1 : u0 + lam * w1 ≤ umax := sr2IvB_le_of_tick hR1.2
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast le_max_left _ _)
    have a2 : u0 + lam * w2 ≤ umax := sr2IvB_le_of_tick hR2.2
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast le_max_right _ _)
    have := sr2IvB_affine_min (m := -umax) (a := -u0) (b := -lam) (by linarith) (by linarith)
      hv1 hv2
    rw [hud]; linarith
  obtain ⟨humax0, hq'⟩ := mem_div hU0 (sr2IvB_mem_loVal rfl) hq
  -- `B ∋ U₀ b₂`
  set BI := mul g.step (sr2IvB_hb p gamma) with hBI
  have hBm : BI.mem (U0 * b2) := mem_mul hU0 (sr2IvB_mem_loVal rfl)
  set bI := lower (divN (add BI q) 2) with hbI
  set bv := bI.loVal with hbv
  have hbvle : bv ≤ (U0 / umax + b2 * U0) / 2 := by
    have := sr2IvB_lower_le (sr2IvB_mem_divN (b := 2) (by norm_num) (mem_add hBm hq'))
    push_cast at this
    rw [← hbv] at this
    linarith
  have impr := fun (b : ℝ) (hbρ : b ≤ (U0 / umax + b2 * U0) / 2) (hb1 : b < 1) =>
    sr2Rad_improve D u u umax U0 Z fv z r a t r0 b2 b hD hu le_rfl humax hU0p hZ0 hf0 hZf hz0 hz1
      hr0 hruz h9a h9t h10l h10r hbasic hb2 hbρ hb1
  split at h
  · -- `b ≥ 1`: excluded
    rename_i c2
    exfalso
    have hb1 : 1 ≤ bv := by
      have h1 : ((srTick : ℤ) : ℝ) ≤ (bI.lo : ℝ) := Int.cast_le.mpr c2
      have h2 := sr2IvB_loVal_mul bI
      rw [← hbv] at h2
      have h3 : 1 * (srTick : ℝ) ≤ bv * srTick := by rw [one_mul, h2]; exact h1
      exact le_of_mul_le_mul_right h3 hT
    have hs : 0 < Real.sqrt fv - Z := by linarith
    have := (impr (1 - (Real.sqrt fv - Z) / 2) (by linarith) (by linarith)).2.1
    have e : (Real.sqrt fv - Z) / (1 - (1 - (Real.sqrt fv - Z) / 2)) = 2 := by
      rw [show 1 - (1 - (Real.sqrt fv - Z) / 2) = (Real.sqrt fv - Z) / 2 by ring]
      field_simp [hs.ne']
    rw [e] at this
    linarith
  rename_i c2
  obtain ⟨zq, hzq, h⟩ := Option.bind_eq_some_iff.mp h
  have hbm : bI.mem bv := sr2IvB_mem_loVal rfl
  obtain ⟨hden1, hzq'⟩ := mem_div (mem_sub (sr2IvB_lower_mem rt) hZ) (sr2IvB_mem_isub 1 hbm) hzq
  push_cast at hden1 hzq'
  set zI := lower (add limit zq) with hzI
  set zc := zI.loVal with hzc
  have hzc_le : zc ≤ z := by
    have h1 : zc ≤ Z + ((lower rt).loVal - Z) / (1 - bv) := sr2IvB_lower_le (mem_add hZ hzq')
    have h2 : ((lower rt).loVal - Z) / (1 - bv) ≤ (Real.sqrt fv - Z) / (1 - bv) :=
      div_le_div_of_nonneg_right (by linarith) hden1.le
    have h3 := (impr bv hbvle (by linarith)).2.1
    linarith
  split at h
  · rename_i c3
    exfalso
    have : 1 < zc := by
      have h1 : ((srTick : ℤ) : ℝ) < (zI.lo : ℝ) := Int.cast_lt.mpr c3
      have h2 := sr2IvB_loVal_mul zI
      rw [← hzc] at h2
      have h3 : 1 * (srTick : ℝ) < zc * srTick := by rw [one_mul, h2]; exact h1
      exact lt_of_mul_lt_mul_right h3 hT.le
    linarith
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  have hzm : zI.mem zc := sr2IvB_mem_loVal rfl
  obtain ⟨hzc0, hw'⟩ := mem_div hZ hzm hw
  set rI := lower (isub 1 w) with hrI
  set Tv := rI.loVal with hTv
  have hTv : Tv ≤ 1 - Z / zc := by
    have := sr2IvB_lower_le (sr2IvB_mem_isub 1 hw'); push_cast at this; exact this
  have hTz : Tv * z ≤ z - Z := by
    have h1 : Z / zc * z ≥ Z := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hzc0]
      exact mul_le_mul_of_nonneg_left hzc_le hZ0.le
    have := mul_le_mul_of_nonneg_right hTv hz0.le
    have e : (1 - Z / zc) * z = z - Z / zc * z := by ring
    linarith
  have hrm : rI.mem Tv := sr2IvB_mem_loVal rfl
  -- `b' = B.lo`
  set Bv := (lower BI).loVal with hBv
  have hBvle : Bv ≤ b2 * U0 := by have := sr2IvB_lower_le hBm; linarith
  have hBv0 : 0 ≤ Bv := by
    have hlo1 : 0 ≤ (sr2IvB_hb p gamma).lo := by
      have := sr2IvB_posMaxL_nonneg [neg (sub p.P.i0 (mul gamma p.H.i0)),
        neg (sub p.P.i1 (mul gamma p.H.i1)), neg (sub p.P.i2 (mul gamma p.H.i2))]
      have h3 := sr2IvB_loVal_mul (sr2IvB_hb p gamma)
      have : (0 : ℝ) ≤ (sr2IvB_hb p gamma).lo := by
        rw [← h3]; exact mul_nonneg this hT.le
      exact_mod_cast this
    have : 0 ≤ BI.lo := by
      rw [hBI]; unfold SrIval.mul
      rw [if_pos ⟨hU0lo, hlo1⟩]
      exact Int.ediv_nonneg (mul_nonneg hU0lo hlo1) srTick_pos.le
    exact div_nonneg (by exact_mod_cast this) hT.le
  have hBm' : (lower BI).mem Bv := sr2IvB_lower_mem _
  have hcore := sr2IvB_rad_core hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r hbasic hb2
  have hprod : Bv * Tv < 1 := by
    rcases le_or_gt Tv 0 with h0 | h0
    · have := mul_nonpos_of_nonneg_of_nonpos hBv0 h0
      linarith
    · have h1 : Bv * Tv ≤ b2 * U0 * Tv := mul_le_mul_of_nonneg_right hBvle h0.le
      have h2 : b2 * U0 * (Tv * z) ≤ b2 * U0 * (z - Z) :=
        mul_le_mul_of_nonneg_left hTz (mul_nonneg hb2 hU0p.le)
      have h3 := hcore.2.2.2.2
      have h4 : (b2 * U0 * Tv) * z < 1 * z := by
        have e : (b2 * U0 * Tv) * z = b2 * U0 * (Tv * z) := by ring
        rw [e]; linarith
      have h5 : b2 * U0 * Tv < 1 := lt_of_mul_lt_mul_right h4 hz0.le
      linarith
  have hpm := sr2IvB_mem_isub 1 (mem_mul hBm' hrm)
  push_cast at hpm
  split at h
  · rename_i c4
    exfalso
    have h1 : ((isub 1 (mul (lower BI) rI)).hi : ℝ) ≤ ((0:ℤ):ℝ) := Int.cast_le.mpr c4
    have h2 := hpm.2
    have h3 := mul_pos (by linarith : (0 : ℝ) < 1 - Bv * Tv) hT
    push_cast at h1
    linarith
  obtain ⟨cq, hcq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  -- `u_min`
  set lo := min (p.rate lI).lo (p.rate hI).lo with hlo
  set umin := (pt lo).loVal with humind
  have humin : umin ≤ u := by
    have a1 : umin ≤ u0 + lam * w1 := sr2IvB_le_of_tick
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast min_le_left _ _) hR1.1
    have a2 : umin ≤ u0 + lam * w2 := sr2IvB_le_of_tick
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast min_le_right _ _) hR2.1
    exact sr2IvB_affine_min a1 a2 hv1 hv2
  have humin0 : 0 < umin := div_pos (by exact_mod_cast lt_min hr1 hr2) hT
  refine ⟨?_, ?_⟩
  · have h1 := sr2IvB_lower_le (mem_sq hzm)
    have h2 : zc ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hzc0.le hzc_le 2
    linarith
  · -- the credit
    have hnum := mem_mul (mem_mul (mem_mul hU0 hrm) (sr2IvB_mem_loVal (rfl : (pt lo).lo = (pt lo).hi)))
      hfm
    split at hcq
    · rename_i c5
      obtain ⟨hDd, hcq'⟩ := mem_div hnum (mem_mul hL (sr2IvB_mem_ofI 1)) hcq
      push_cast at hDd hcq'
      have hc := sr2IvB_lower_le hcq'
      rcases le_or_gt Tv 0 with h0 | h0
      · have : U0 * Tv * umin * fv ≤ 0 := by
          have := mul_nonneg (mul_nonneg hU0p.le humin0.le) hf0.le
          have e : U0 * Tv * umin * fv = (U0 * umin * fv) * Tv := by ring
          rw [e]; exact mul_nonpos_of_nonneg_of_nonpos this h0
        have : U0 * Tv * umin * fv / (D * 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hDd.le
        linarith
      · have hk := sr2IvB_rad_credit (b' := 0) hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r
          hbasic hb2 humin h0.le hTz (by positivity)
        have : U0 * Tv * umin * fv / (D * 1) ≤ t := by
          rw [div_le_iff₀ hDd]; linarith
        linarith
    · rename_i c5
      obtain ⟨hDd, hcq'⟩ := mem_div hnum (mem_mul hL hpm) hcq
      have hc := sr2IvB_lower_le hcq'
      rcases le_or_gt Tv 0 with h0 | h0
      · have : U0 * Tv * umin * fv ≤ 0 := by
          have := mul_nonneg (mul_nonneg hU0p.le humin0.le) hf0.le
          have e : U0 * Tv * umin * fv = (U0 * umin * fv) * Tv := by ring
          rw [e]; exact mul_nonpos_of_nonneg_of_nonpos this h0
        have : U0 * Tv * umin * fv / (D * (1 - Bv * Tv)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg this hDd.le
        linarith
      · have hk := sr2IvB_rad_credit (b' := Bv) hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r
          hbasic hb2 humin h0.le hTz hBvle
        have : U0 * Tv * umin * fv / (D * (1 - Bv * Tv)) ≤ t := by
          rw [div_le_iff₀ hDd]; linarith
        linarith

end Sr2IvBRad

end Modular
end APSPResearch
