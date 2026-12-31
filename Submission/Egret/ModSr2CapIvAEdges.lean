/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvAEdges of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvACorner
import Submission.Egret.ModSr2Edges
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part A: `edgeIter`, `cornerEdges` and the minus corners
(ModSr2CapIvAEdges)

Soundness of the `edgeIter` and `cornerEdges` (ModSr2CapMove §3, edges.md) and of `corners`
in the minus case.

* `sr2IvA_g`, `sr2IvA_edgeIter`: the interval iteration encloses the real iterates of
  `V ↦ e + C(H₀/(1−V) − d_*)`, all below `1`.
* `sr2IvA_iter_fix`: an iteration of a monotone map that ends above its start is increasing,
  hence `V₆ ≤ g(V₆)` (the `hfix` field of `Sr2EdHyp`).
* `Sr2IvAEdPart`, `sr2IvA_cornerEdges`: the `Sr2EdHyp` fields produced by `cornerEdges`.
* `sr2IvA_corners_minus`: `corners … false … = some W` gives `W < 1`, the two cut tests and
  the core of (7) (`Sr2IvACore … false`), by `sr2Corner_basic` or by `Sr2EdHyp.main`.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvAEdges

/-- The intercept map of edges.md. -/
noncomputable def sr2IvA_g (e C H0 sh V : ℝ) : ℝ := e + C * (H0 / (1 - V) - sh)

theorem sr2IvA_edgeIter {eI CI HI shI : SrIval} {e C H0 sh : ℝ} (he : eI.mem e)
    (hC : CI.mem C) (hH : HI.mem H0) (hsh : shI.mem sh) :
    ∀ (n : ℕ) {VI R : SrIval} {v : ℝ}, edgeIter eI CI HI shI n VI = some R → VI.mem v →
      R.mem ((sr2IvA_g e C H0 sh)^[n] v) ∧ ∀ k < n, (sr2IvA_g e C H0 sh)^[k] v < 1
  | 0, VI, R, v, h, hv => by
    simp only [edgeIter, Option.some.injEq] at h; subst h
    exact ⟨hv, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, VI, R, v, h, hv => by
    simp only [edgeIter, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, h⟩ := h
    have h1 := sr2IvA_mem_isub 1 hv
    push_cast at h1
    obtain ⟨hpos, hqm⟩ := mem_div hH h1 hq
    have hg : (add eI (mul CI (sub q shI))).mem (sr2IvA_g e C H0 sh v) :=
      mem_add he (mem_mul hC (mem_sub hqm hsh))
    obtain ⟨hR, hlt⟩ := sr2IvA_edgeIter he hC hH hsh n h hg
    refine ⟨by rwa [Function.iterate_succ_apply], fun k hk => ?_⟩
    rcases k with _ | k
    · simp; linarith
    · rw [Function.iterate_succ_apply]; exact hlt k (by omega)

theorem sr2IvA_g_mono {e C H0 sh : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H0) {x y : ℝ} (hxy : x ≤ y)
    (hy : y < 1) : sr2IvA_g e C H0 sh x ≤ sr2IvA_g e C H0 sh y := by
  unfold sr2IvA_g
  have h1 : H0 / (1 - x) ≤ H0 / (1 - y) :=
    div_le_div_of_nonneg_left hH (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC]

/-- An iteration of a monotone map (on `(−∞, 1)`) that ends above its start satisfies
`gⁿ(a) ≤ g(gⁿ(a))`. -/
theorem sr2IvA_iter_fix (g : ℝ → ℝ) (hmono : ∀ x y, x ≤ y → y < 1 → g x ≤ g y) (a : ℝ)
    (n : ℕ) (hlt : ∀ k ≤ n, g^[k] a < 1) (hgt : a < g^[n] a) : g^[n] a ≤ g (g^[n] a) := by
  rcases le_total a (g a) with h | h
  · have key : ∀ k ≤ n, g^[k] a ≤ g^[k + 1] a := by
      intro k hk
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [Function.iterate_succ_apply' g (k + 1), Function.iterate_succ_apply' g k]
        exact hmono _ _ (by simpa [Function.iterate_succ_apply'] using ih (by omega))
          (by simpa [Function.iterate_succ_apply'] using hlt (k + 1) hk)
    simpa [Function.iterate_succ_apply'] using key n le_rfl
  · exfalso
    have key : ∀ k ≤ n, g^[k + 1] a ≤ g^[k] a := by
      intro k hk
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [Function.iterate_succ_apply' g (k + 1), Function.iterate_succ_apply' g k]
        exact hmono _ _ (by simpa [Function.iterate_succ_apply'] using ih (by omega))
          (hlt k (by omega))
    have key2 : ∀ k ≤ n, g^[k] a ≤ a := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => exact (key k (by omega)).trans (ih (by omega))
    linarith [key2 n le_rfl]

theorem sr2IvA_mlo_a (a : SrIval) (l : List SrIval) : ((minLo a l).lo : ℝ) ≤ a.lo := by
  exact_mod_cast sr2IvA_minLo_le_a a l

theorem sr2IvA_mlo_mem (a : SrIval) (l : List SrIval) {J : SrIval} (hJ : J ∈ l) :
    ((minLo a l).lo : ℝ) ≤ J.lo := by
  exact_mod_cast sr2IvA_minLo_le_mem a l hJ

theorem sr2IvA_mem_lo' {I : SrIval} {x : ℝ} (h : I.mem x) : I.mem ((I.lo : ℝ) / srTick) := by
  have hT := sr2IvA_T
  refine ⟨by rw [div_mul_cancel₀ _ hT.ne'], ?_⟩
  rw [div_mul_cancel₀ _ hT.ne']; exact h.1.trans h.2

/-- The `Sr2EdHyp` fields produced by `cornerEdges` (edges route), for every `W₁` below the
returned coefficient `R`. -/
structure Sr2IvAEdPart (s t : Fin 3 → ℝ) (e c C D U d H0 p dst b0 V v0 : ℝ) (R : SrIval) :
    Prop where
  hsplit : (d < 0 ∧ C = c ∧ 1 ≤ U ∧ D = d / U ∧ dst = d ∧ b0 = H0 ∧
      v0 ≤ (e - H0 - c * d) / (1 - c * d)) ∨ (dst = D ∧ b0 = p ∧ 0 ≤ D)
  hV : e < V
  hqC : C < 1 - V
  hqH : C * H0 < (1 - V) ^ 2
  hguard : C + H0 ≤ 1 - e + C * dst
  hfix : V ≤ e + C * (H0 / (1 - V) - dst)
  hv0 : v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2)
  hv00 : 0 < v0
  tV : ∀ W1 : ℝ, W1 * srTick ≤ R.lo → 1 ≤ (1 - W1) * srF (s 1) e (t 1) V
  tv0 : ∀ W1 : ℝ, W1 * srTick ≤ R.lo → W1 ≤ 1 →
    1 ≤ (1 - 0) * srF (s 0) e (t 0) b0 + (1 - W1) * srF (s 1) e (t 1) v0

set_option maxHeartbeats 1600000 in
/-- The common core of both edges branches of `cornerEdges`. -/
theorem sr2IvA_edCore {box : Box} {CI HI shI b0I tfI VI rI Wz a3 a4 F0 F1 aI W1a : SrIval}
    {s t : Fin 3 → ℝ} {e C H0 dst b0 v0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e)
    (hte : ∀ i, t i = 2 * s i - e) (he0 : 0 < e)
    (hCm : CI.mem C) (hC0 : 0 < C) (hHm : HI.mem H0) (hH0 : 0 < H0) (hshm : shI.mem dst)
    (hb0m : b0I.mem b0) (htfm : tfI.mem v0)
    (hV : edgeIter box.e CI HI shI 6 box.e = some VI)
    (hr : div (mul CI HI) (sq (isub 1 VI)) = some rI)
    (ck1 : 0 < (sub (isub 1 VI) CI).lo) (ck2 : 0 < (isub 1 rI).lo) (ck3 : 0 < (sub VI box.e).lo)
    (ck4 : 0 ≤ (sub (sub (add (isub 1 box.e) (mul CI shI)) CI) HI).lo)
    (hWz : cornerAxis box 1 (sub VI box.e) = some Wz)
    (ha3 : div CI (isub 1 VI) = some a3)
    (ha4 : div (mul b0I (addI a3 1)) (isub 1 rI) = some a4)
    (htf : v0 * srTick ≤ (sub VI a4).lo) (htf0 : 0 < tfI.lo)
    (hF0 : cornerF box 0 b0I = some F0) (hF1 : cornerF box 1 tfI = some F1)
    (hda : div (isub 1 F0) F1 = some aI) :
    let V := (sr2IvA_g e C H0 dst)^[6] e
    e < V ∧ C < 1 - V ∧ C * H0 < (1 - V) ^ 2 ∧ C + H0 ≤ 1 - e + C * dst ∧
      V ≤ e + C * (H0 / (1 - V) - dst) ∧
      v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2) ∧ 0 < v0 ∧
      (∀ W1 : ℝ, W1 * srTick ≤ (minLo (minLo W1a [Wz]) [isub 1 aI]).lo →
        1 ≤ (1 - W1) * srF (s 1) e (t 1) V) ∧
      (∀ W1 : ℝ, W1 * srTick ≤ (minLo (minLo W1a [Wz]) [isub 1 aI]).lo → W1 ≤ 1 →
        1 ≤ (1 - 0) * srF (s 0) e (t 0) b0 + (1 - W1) * srF (s 1) e (t 1) v0) := by
  intro V
  have hT := sr2IvA_T
  obtain ⟨hVm, hlt⟩ := sr2IvA_edgeIter he hCm hHm hshm 6 hV he
  have hq1 : (isub 1 VI).mem (1 - V) := by
    have := sr2IvA_mem_isub 1 hVm; push_cast at this; exact this
  have hqC : C < 1 - V := by have := sr2IvA_pos (mem_sub hq1 hCm) ck1; linarith
  have hVe : e < V := by have := sr2IvA_pos (mem_sub hVm he) ck3; linarith
  obtain ⟨hq2, hrm⟩ := mem_div (mem_mul hCm hHm) (mem_sq hq1) hr
  have hqH : C * H0 < (1 - V) ^ 2 := by
    have h1 := sr2IvA_pos (sr2IvA_mem_isub 1 hrm) ck2
    push_cast at h1
    have : C * H0 / (1 - V) ^ 2 < 1 := by linarith
    rwa [div_lt_one hq2] at this
  have hguard : C + H0 ≤ 1 - e + C * dst := by
    have h1 := sr2IvA_nonneg (mem_sub (mem_sub (mem_add (sr2IvA_mem_isub 1 he)
      (mem_mul hCm hshm)) hCm) hHm) ck4
    push_cast at h1; linarith
  have hfix : V ≤ e + C * (H0 / (1 - V) - dst) := by
    have := sr2IvA_iter_fix (sr2IvA_g e C H0 dst)
      (fun x y hxy hy => sr2IvA_g_mono hC0.le hH0.le hxy hy) e 6
      (fun k hk => by
        rcases Nat.lt_or_ge k 6 with h | h
        · exact hlt k h
        · have : k = 6 := by omega
          subst this; show V < 1; linarith)
      hVe
    exact this
  obtain ⟨-, ha3m⟩ := mem_div hCm hq1 ha3
  obtain ⟨-, ha4m⟩ := mem_div (mem_mul hb0m (sr2IvA_mem_addI 1 ha3m))
    (sr2IvA_mem_isub 1 hrm) ha4
  have htm := mem_sub hVm ha4m
  push_cast at htm
  have hv0 : v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2) := by
    have := sr2IvA_le_hi htm htf
    rwa [add_comm (C / (1 - V)) 1] at this
  have hv00 : 0 < v0 := sr2IvA_pos htfm htf0
  set Rm := minLo (minLo W1a [Wz]) [isub 1 aI] with hRm
  have hRz : (Rm.lo : ℝ) ≤ Wz.lo :=
    (sr2IvA_mlo_a _ _).trans (sr2IvA_mlo_mem _ _ (by simp))
  refine ⟨hVe, hqC, hqH, hguard, hfix, hv0, hv00, fun W1 hW1 => ?_, fun W1 hW1 hW11 => ?_⟩
  · have := sr2IvA_cornerAxis hWz hs.2.1 he ht.2.1 (mem_sub hVm he) (hte 1) he0 (hW1.trans hRz)
    rwa [add_sub_cancel] at this
  · obtain ⟨-, -, hP0, hF0m⟩ := sr2IvA_cornerF hF0 hs.1 he ht.1 hb0m
    obtain ⟨-, -, hP1, hF1m⟩ := sr2IvA_cornerF hF1 hs.2.1 he ht.2.1 htfm
    obtain ⟨hP1pos, ham⟩ := mem_div (sr2IvA_mem_isub 1 hF0m) hF1m hda
    have hW := sr2IvA_le_hi (sr2IvA_mem_isub 1 ham)
      (hW1.trans (sr2IvA_mlo_mem _ _ (by simp)))
    push_cast at hW
    have g0 := sr2F_ge_poly (s 0) e (t 0) b0 hP0
    have g1 := sr2F_ge_poly (s 1) e (t 1) v0 hP1
    set Q0 := b0 * (2 * s 0 - b0) / (e * t 0)
    set Q1 := v0 * (2 * s 1 - v0) / (e * t 1)
    have h1 : 1 - Q0 ≤ (1 - W1) * Q1 := by
      have : (1 - Q0) / Q1 ≤ 1 - W1 := by linarith
      rwa [div_le_iff₀ hP1pos] at this
    nlinarith [mul_le_mul_of_nonneg_left g1 (by linarith : (0:ℝ) ≤ 1 - W1)]

set_option maxHeartbeats 3200000 in
/-- **`cornerEdges`** (edges.md; minus case, `X' = −Xb`, `H₀ = Xb`, oriented threshold `−d₀`):
the mixed test at `(p, e − p)` with `W₀ = 0`; for `X'.hi ≥ 0` the ordinary short intercept; for
`X'.hi < 0` the fields of `Sr2EdHyp` that the iteration and the two new tests produce. -/
theorem sr2IvA_cornerEdges {box : Box} {cI UI dI CI DI TI XI pI R : SrIval}
    (h : cornerEdges box cI UI dI CI DI TI XI pI = some R)
    {s t : Fin 3 → ℝ} {e c U d0 C D Xb p : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e)
    (hte : ∀ i, t i = 2 * s i - e) (he0 : 0 < e)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hU : UI.mem U) (hd : dI.mem d0)
    (hCm : CI.mem C) (hCl : C * srTick = CI.lo) (hC0 : 0 < C) (hDm : DI.mem D)
    (hTm : TI.mem (-Xb + D)) (hXm : XI.mem (-Xb)) (hpm : pI.mem p)
    (hDs : 0 < dI.lo → D = -d0 / U) (hDn : ¬ 0 < dI.lo → 0 ≤ D) :
    R.lo = R.hi ∧
    (∀ W1 : ℝ, W1 * srTick ≤ R.lo → W1 ≤ 1 →
      1 ≤ (1 - 0) * srF (s 0) e (t 0) p + (1 - W1) * srF (s 1) e (t 1) (e - p)) ∧
    (0 ≤ XI.hi → ∀ W1 : ℝ, W1 * srTick ≤ R.lo →
      1 ≤ (1 - W1) * srF (s 1) e (t 1) (e + C * (D * e - (-Xb + D)) / (1 - C * D))) ∧
    (XI.hi < 0 → ∃ dst b0 V v0, Sr2IvAEdPart s t e c C D U (-d0) Xb p dst b0 V v0 R) := by
  have hT := sr2IvA_T
  have h0m : (ofI 0).mem 0 := by simpa using sr2IvA_mem_ofI 0
  unfold cornerEdges at h
  obtain ⟨W1a, hW1a, h⟩ := Option.bind_eq_some_iff.mp h
  have tP : ∀ W1 : ℝ, W1 * srTick ≤ W1a.lo → W1 ≤ 1 →
      1 ≤ (1 - 0) * srF (s 0) e (t 0) p + (1 - W1) * srF (s 1) e (t 1) (e - p) :=
    fun W1 h1 h2 => sr2IvA_cornerEdge (si := s 0) (sj := s 1) hW1a he ht.1 ht.2.1 h0m hpm
      (hte 0) (hte 1) he0 (by norm_num) h1 h2
  by_cases hX : 0 ≤ XI.hi
  · rw [if_pos hX] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Wz, hWz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := (Option.some.inj h).symm
    refine ⟨rfl, fun W1 h1 h2 => tP W1 (h1.trans (sr2IvA_mlo_a _ _)) h2,
      fun _ W1 h1 => ?_, fun h' => absurd hX (not_le.mpr h')⟩
    have hzm := (mem_div (mem_mul hCm (mem_sub (mem_mul hDm he) hTm))
      (sr2IvA_mem_isub 1 (mem_mul hCm hDm)) hz).2
    push_cast at hzm
    exact sr2IvA_cornerAxis hWz hs.2.1 he ht.2.1 hzm (hte 1) he0
      (h1.trans (sr2IvA_mlo_mem _ _ (by simp)))
  rw [if_neg hX] at h
  have hX' : XI.hi < 0 := not_le.mp hX
  have hHm : (neg XI).mem Xb := by simpa using mem_neg hXm
  have hH0 : 0 < Xb := by have := neg_of_hi_neg hXm hX'; linarith
  by_cases hsp : 0 < dI.lo
  · simp only [hsp, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ↓reduceIte,
      Option.ite_none_left_eq_some, not_or, not_lt, not_le, ne_eq, Decidable.not_not,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Option.bind_some] at h
    obtain ⟨⟨⟨hCc, -⟩, hU1⟩, VI, hV, rI, hr, ⟨⟨ck1, ck2⟩, ck3⟩, ck4, Wz, hWz, a3, ha3, a4, ha4,
      a5, ha5, ⟨tf0, -⟩, F0, hF0, F1, hF1, aI, hda, rfl⟩ := h
    have hshm : (neg dI).mem (-d0) := mem_neg hd
    set v0 := ((minLo (sub VI a4) [a5]).lo : ℝ) / srTick with hv0d
    have htfm : (minLo (sub VI a4) [a5]).mem v0 := sr2IvA_mem_lo rfl
    have htf : v0 * srTick ≤ (sub VI a4).lo := by
      rw [hv0d, div_mul_cancel₀ _ hT.ne']; exact sr2IvA_mlo_a _ _
    obtain ⟨hVe, hqC, hqH, hguard, hfix, hv0, hv00, tV, tv0⟩ :=
      sr2IvA_edCore (W1a := W1a) hs ht he hte he0 hCm hC0 hHm hH0 hshm hHm htfm hV hr ck1 ck2 ck3
        ck4 hWz ha3 ha4 htf tf0 hF0 hF1 hda
    refine ⟨rfl, fun W1 h1 h2 => tP W1 (h1.trans ((sr2IvA_mlo_a _ _).trans
      (sr2IvA_mlo_a _ _))) h2, fun h' => absurd h' hX, fun _ => ⟨-d0, Xb, (sr2IvA_g e C Xb (-d0))^[6] e, v0, ?_⟩⟩
    have hd0 : 0 < d0 := sr2IvA_pos hd hsp
    have hcc : C = c := by
      have h1 : c * srTick = cI.lo := le_antisymm (by rw [hcpt]; exact hc.2) hc.1
      have h2 : C * srTick = c * srTick := by rw [hCl, h1]; exact_mod_cast hCc
      exact mul_right_cancel₀ hT.ne' h2
    have ha5m := (mem_div (mem_sub (mem_sub he hHm) (mem_mul hc hshm))
      (sr2IvA_mem_isub 1 (mem_mul hc hshm)) ha5).2
    push_cast at ha5m
    have hv5 : v0 ≤ (e - Xb - c * -d0) / (1 - c * -d0) := by
      refine sr2IvA_le_hi ha5m ?_
      rw [hv0d, div_mul_cancel₀ _ hT.ne']; exact sr2IvA_mlo_mem _ _ (by simp)
    exact ⟨Or.inl ⟨by linarith, hcc, sr2IvA_one_le hU hU1, hDs hsp, rfl, rfl, hv5⟩, hVe, hqC,
      hqH, hguard, hfix, hv0, hv00, tV, tv0⟩
  · simp only [hsp, decide_false, Bool.false_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte,
      Option.ite_none_left_eq_some, not_or, not_lt, not_le, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.bind_some] at h
    obtain ⟨VI, hV, rI, hr, ⟨⟨ck1, ck2⟩, ck3⟩, ck4, Wz, hWz, a3, ha3, a4, ha4,
      ⟨tf0, -⟩, F0, hF0, F1, hF1, aI, hda, rfl⟩ := h
    set v0 := ((sub VI a4).lo : ℝ) / srTick with hv0d
    have hgood : ∃ x, (sub VI a4).mem x := by
      obtain ⟨VIm, -⟩ := sr2IvA_edgeIter he hCm hHm hDm 6 hV he
      have hq1 := sr2IvA_mem_isub 1 VIm
      obtain ⟨-, hrm⟩ := mem_div (mem_mul hCm hHm) (mem_sq hq1) hr
      obtain ⟨-, ha3m⟩ := mem_div hCm hq1 ha3
      obtain ⟨-, ha4m⟩ := mem_div (mem_mul hpm (sr2IvA_mem_addI 1 ha3m))
        (sr2IvA_mem_isub 1 hrm) ha4
      exact ⟨_, mem_sub VIm ha4m⟩
    obtain ⟨x, hx⟩ := hgood
    have htfm : (sub VI a4).mem v0 := sr2IvA_mem_lo' hx
    have htf : v0 * srTick ≤ (sub VI a4).lo := by rw [hv0d, div_mul_cancel₀ _ hT.ne']
    obtain ⟨hVe, hqC, hqH, hguard, hfix, hv0, hv00, tV, tv0⟩ :=
      sr2IvA_edCore (W1a := W1a) hs ht he hte he0 hCm hC0 hHm hH0 hDm hpm htfm hV hr ck1 ck2 ck3
        ck4 hWz ha3 ha4 htf tf0 hF0 hF1 hda
    refine ⟨rfl, fun W1 h1 h2 => tP W1 (h1.trans ((sr2IvA_mlo_a _ _).trans
      (sr2IvA_mlo_a _ _))) h2, fun h' => absurd h' hX, fun _ => ⟨D, p, (sr2IvA_g e C Xb D)^[6] e, v0, ?_⟩⟩
    exact ⟨Or.inr ⟨rfl, rfl, hDn hsp⟩, hVe, hqC, hqH, hguard, hfix, hv0, hv00, tV, tv0⟩

set_option maxHeartbeats 6400000 in
/-- **`corners`, minus case** (`a = 2`, `b = 0`, `X' = −Xb`, threshold `−d₀`): coefficients
`W` enclosed by the result with `W < 1`, the two cut tests and the core of (7), through
`sr2Corner_basic` (basic route) or `Sr2EdHyp.main` (edges route). -/
theorem sr2IvA_corners_minus {box : Box} {cI UI dI alphaI : SrIval} {WI : V3}
    (h : corners box cI UI dI false alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i) (hs1 : s 1 = 1)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hc0 : 0 < c) (hU : UI.mem U) (hU1 : 1 ≤ U)
    (hα : alphaI.mem α) (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000) ∧
      1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000) ∧
      Sr2IvACore s t W e Xb c U α d0 false := by
  have hT := sr2IvA_T
  have h0m : (ofI 0).mem 0 := by simpa using sr2IvA_mem_ofI 0
  simp only [corners, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Bool.false_eq_true, ↓reduceIte,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨CI, DI⟩, htl, hck, za, hza, Wa, hWa, W2e, hW2e, h⟩ := h
  simp only at hck h hza hW2e
  obtain ⟨⟨⟨⟨⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩, ck5⟩, ck6⟩, ck7⟩ := hck
  have hX1 : (mulInt (-1) box.X).mem (-Xb) := by simpa using mem_mulInt (n := -1) hX
  have hd1 : (mulInt (-1) dI).mem (-d0) := by simpa using mem_mulInt (n := -1) hd
  obtain ⟨hCpt, D, hDm, hpl, hDs', hDn'⟩ :=
    sr2IvA_tangentLine htl hc hc0 hU hU1 hα hα0 hd1 ck2
  have hmhi : (mulInt (-1) dI).hi = -dI.lo := by simp [mulInt]
  have hDs : 0 < dI.lo → D = -d0 / U := fun h' => hDs' (by rw [hmhi]; omega) rfl
  have hDn : ¬ 0 < dI.lo → 0 ≤ D := fun h' => hDn' (by rw [hmhi]; omega)
  set C := (CI.lo : ℝ) / srTick with hCdef
  have hCm : CI.mem C := sr2IvA_mem_lo hCpt
  have hCl : C * srTick = CI.lo := by rw [hCdef, div_mul_cancel₀ _ hT.ne']
  have he0 : 0 < e := sr2IvA_pos he ck1
  have hC0 : 0 < C := sr2IvA_pos hCm ck2
  have hC1 : C < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hCm) ck3; push_cast at this; linarith
  have hD1 : D < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hDm) ck4; push_cast at this; linarith
  have hD0 : -1 < D := by
    have := sr2IvA_pos (sr2IvA_mem_addI 1 hDm) ck5; push_cast at this; linarith
  have hTm : (add (mulInt (-1) box.X) DI).mem (-Xb + D) := mem_add hX1 hDm
  have hT1 : -Xb + D < e := by have := sr2IvA_pos (mem_sub he hTm) ck6; linarith
  have hT0 : -e < -Xb + D := by have := sr2IvA_pos (mem_add he hTm) ck7; linarith
  have hzam := (mem_div (mem_mul hCm (mem_sub he hTm)) (sr2IvA_mem_isub 1 hCm) hza).2
  push_cast at hzam
  have haxA : ∀ W2 : ℝ, W2 * srTick ≤ Wa.lo →
      1 ≤ (1 - W2) * srF (s 2) e (t 2) (e + C * (e - (-Xb + D)) / (1 - C)) :=
    fun W2 h' => sr2IvA_cornerAxis hWa hs.2.2 he ht.2.2 hzam (hte 2) he0 h'
  have hxm : (divN (add box.e (mulInt (-1) (add (mulInt (-1) box.X) DI))) 2).mem
      ((e - (-Xb + D)) / 2) := by
    have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add he (mem_mulInt (n := -1) hTm))
    push_cast at this; convert this using 1; ring
  have hmix : ∀ W2 : ℝ, W2 * srTick ≤ W2e.lo → W2 ≤ 1 →
      1 ≤ (1 - W2) * srF (s 2) e (t 2) ((e + (-Xb + D)) / 2) +
        (1 - 0) * srF (s 0) e (t 0) ((e - (-Xb + D)) / 2) := by
    intro W2 h1 h2
    have := sr2IvA_cornerEdge (si := s 0) (sj := s 2) hW2e he ht.1 ht.2.2 h0m hxm (hte 0) (hte 2)
      he0 (by norm_num) h1 h2
    have e1 : e - (e - (-Xb + D)) / 2 = (e + (-Xb + D)) / 2 := by ring
    rw [e1] at this; linarith
  have hBm := mem_sub hTm (mem_mul hDm he)
  by_cases hBT : 0 < (sub (add (mulInt (-1) box.X) DI) (mul DI box.e)).lo
  · rw [if_pos hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1e, hW1e, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, -, -, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    set W2 := ((minLo (minLo Wa [W2e]) [W1e]).lo : ℝ) / srTick with hW2d
    have hW2m : (minLo (minLo Wa [W2e]) [W1e]).mem W2 := sr2IvA_mem_lo rfl
    have l2 := sr2IvA_W_one hW2m hw2
    have hW2a : W2 * srTick ≤ Wa.lo := hW2m.2.trans ((sr2IvA_mlo_a _ _).trans (sr2IvA_mlo_a _ _))
    have hW2b : W2 * srTick ≤ W2e.lo :=
      hW2m.2.trans ((sr2IvA_mlo_a _ _).trans (sr2IvA_mlo_mem _ _ (by simp)))
    refine ⟨![0, 0, W2], ⟨h0m, h0m, hW2m⟩, fun i => by fin_cases i <;> simp <;> linarith,
      by simpa using sr2IvA_cut hF0 hc0' hs.1 he ht.1 h0m (by norm_num),
      sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have hB0 : 0 < -Xb + D - D * e := sr2IvA_pos hBm hBT
    have hpm := (mem_div hBm (sr2IvA_mem_isub 1 hDm) hp).2
    push_cast at hpm
    have hOK : Sr2IvACornerOK s t ![0, 0, W2] e (-Xb) C D 2 0 := by
      intro x hx0 hY hpl'
      refine sr2Corner_basic s t ![0, 0, W2] e (-Xb) C D (a := 2) (b := 0) (by decide)
        (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
        hC0 hC1 hD0 hD1 hT0 hT1 (haxA W2 hW2a) (by simp) (fun _ => by simp)
        (fun h => absurd h (not_le.mpr hB0)) (by simpa using hmix W2 hW2b l2.le) (fun _ => ?_)
        (fun h => absurd h (not_le.mpr hB0)) x hx0 hY hpl'
      have := sr2IvA_cornerEdge (si := s 1) (sj := s 2) hW1e he ht.2.1 ht.2.2 h0m
        (mem_sub he hpm) (hte 1) (hte 2) he0 (by norm_num) (hW2m.2.trans (sr2IvA_mlo_mem _ _
          (by simp))) l2.le
      have e1 : e - (e - (-Xb + D - D * e) / (1 - D)) = (-Xb + D - D * e) / (1 - D) := by ring
      rw [e1] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    intro x hx0 hx1 hY hang
    exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa [sub_neg_eq_add] using hang)
  · rw [if_neg hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hp0 : p.lo ≤ 0
    · rw [if_pos hp0] at h; simp at h
    rw [if_neg hp0] at h
    obtain ⟨W1I, hW1, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, -, hw1, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    have hpm := (mem_div (mem_sub (mem_mul hDm he) hTm) (sr2IvA_mem_addI 1 hDm) hp).2
    push_cast at hpm
    set pr := (D * e - (-Xb + D)) / (D + 1) with hprd
    have hp0' : 0 < pr := sr2IvA_pos hpm (by omega)
    have hB0 : -Xb + D - D * e < 0 := by
      have := (div_pos_iff_of_pos_right (by linarith : (0:ℝ) < D + 1)).mp hp0'; linarith
    obtain ⟨hRpt, tP, tAx, tEd⟩ := sr2IvA_cornerEdges hW1 hs ht he hte he0 hc hcpt hU hd hCm hCl
      hC0 hDm hTm hX1 hpm hDs hDn
    set W1 := (W1I.lo : ℝ) / srTick with hW1d
    set W2 := ((minLo Wa [W2e]).lo : ℝ) / srTick with hW2d
    have hW1m : W1I.mem W1 := sr2IvA_mem_lo hRpt
    have hW1R : W1 * srTick ≤ W1I.lo := by rw [hW1d, div_mul_cancel₀ _ hT.ne']
    have hW2m : (minLo Wa [W2e]).mem W2 := sr2IvA_mem_lo rfl
    have l1 := sr2IvA_W_one hW1m hw1
    have l2 := sr2IvA_W_one hW2m hw2
    have hW2a : W2 * srTick ≤ Wa.lo := hW2m.2.trans (sr2IvA_mlo_a _ _)
    have hW2b : W2 * srTick ≤ W2e.lo := hW2m.2.trans (sr2IvA_mlo_mem _ _ (by simp))
    refine ⟨![0, W1, W2], ⟨h0m, hW1m, hW2m⟩, fun i => by fin_cases i <;> simp <;> linarith,
      by simpa using sr2IvA_cut hF0 hc0' hs.1 he ht.1 h0m (by norm_num),
      sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have tP' := tP W1 hW1R l1.le
    have epr : pr = (Xb - D * (1 - e)) / (1 + D) := by rw [hprd]; ring
    by_cases hXh : 0 ≤ (mulInt (-1) box.X).hi
    · have hax1n := tAx hXh W1 hW1R
      have hOK : Sr2IvACornerOK s t ![0, W1, W2] e (-Xb) C D 2 0 := by
        intro x hx0 hY hpl'
        refine sr2Corner_basic s t ![0, W1, W2] e (-Xb) C D (a := 2) (b := 0) (by decide)
          (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
          hC0 hC1 hD0 hD1 hT0 hT1 (haxA W2 hW2a) (by simp)
          (fun h => absurd h (not_lt.mpr hB0.le)) (fun _ => hax1n)
          (by simpa using hmix W2 hW2b l2.le) (fun h => absurd h (not_lt.mpr hB0.le))
          (fun _ => ?_) x hx0 hY hpl'
        rw [add_comm 1 D]
        simpa using tP'
      intro x hx0 hx1 hY hang
      exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa [sub_neg_eq_add] using hang)
    · have hXh' : (mulInt (-1) box.X).hi < 0 := not_le.mp hXh
      obtain ⟨dst, b0, V, v0, part⟩ := tEd hXh'
      have hH0 : 0 < Xb := by have := neg_of_hi_neg hX1 hXh'; linarith
      have hEd : Sr2EdHyp s t ![0, W1, W2] e c C D U α (-d0) Xb dst b0 V v0 := by
        refine
          { he := he0, hs := hes, hs1 := hs1, ht := hte,
            hW := fun i => by fin_cases i <;> simp <;> linarith,
            hc := hc0, hC0 := hC0, hC1 := hC1, hD0 := hD0, hD1 := hD1, hU := by linarith,
            hα := hα0, hH0 := hH0, hT0 := hT0, hT1 := hT1, hB0 := hB0,
            hsplit := ?_, hV := part.hV, hqC := part.hqC, hqH := part.hqH,
            hguard := part.hguard, hfix := part.hfix, hv0 := part.hv0, hv00 := part.hv00,
            tA := by simpa using haxA W2 hW2a, tB := by simp,
            tM := by simpa using hmix W2 hW2b l2.le,
            tP := ?_, tV := by simpa using part.tV W1 hW1R,
            tv0 := by simpa using part.tv0 W1 hW1R l1.le }
        · rcases part.hsplit with hh | ⟨h1, h2, h3⟩
          · exact Or.inl hh
          · exact Or.inr ⟨h1, by rw [h2, ← epr], h3⟩
        · rw [← epr]; simpa using tP'
      intro x hx0 hx1 hY hang
      have hYx : x 2 + x 0 + x 1 - e = x 0 + x 1 + x 2 - e := by ring
      have hfe : Sr2EdFeas e c C D U α (-d0) Xb (x 0) (x 1) (x 2) := by
        refine ⟨hx0 0, hx0 1, hx0 2, hx1, by linarith, ?_, ?_⟩
        · rw [hYx]; simpa using hang
        · rw [hYx]
          exact hpl _ _ (by linarith) (by simpa using hang)
      rw [sr2Phi3_eq]
      exact hEd.main hfe

end Sr2IvAEdges

end Modular
end APSPResearch
