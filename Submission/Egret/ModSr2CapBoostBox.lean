/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostBox of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapRealLeaf
import Submission.Egret.ModSr2CapIvBRad
import Submission.Egret.ModSr2CapBoostDefs
set_option maxHeartbeats 1800000

/-!
# Cap item 2: radial groups, box → real leaves (ModSr2CapBoostBox)

For the two paths of a radial sector group (`checkGroup … (.radial gu gz side main)`):

* `Sr2BstCtx` — as `Sr2CRCtx` (ModSr2CapRealLeaf) but for any `aux` (the guide has
  `aux = some limit`); `Sr2BstCtx.ofCR` converts a main-path context;
* `sr2Bst_boosted_facts` — a passing `boosted` comes from a passing `horizontal`, its credit is a
  point, and either `f' = f` or `(limit²).hi < f.lo`;
* `sr2Bst_sign` — `sr2CR_sign` with a general credit `cr` (cost `T* − cr`);
* `sr2Bst_hor` — `sr2CR_hor` with the explicit `b₂ = (sr2IvB_hb p γ).loVal` of `boosted`;
* `sr2Bst_guideInterval` — a guide trace gives `Sr2BstGuideLeaf` on `[vlo, vhi]`;
* `sr2Bst_mainInterval` — a main trace against the guide gives `Sr2BstMainLeaf` on `[vlo, vhi]`
  (the boosted implication is `sr2IvB_boosted`).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2BstBox

/-- The real data of a path, any `aux` (see `Sr2CRCtx`). -/
structure Sr2BstCtx (p : Path) (pts : List V3) (s t m : Fin 3 → ℝ) (e bs Cr u0 lam : ℝ)
    (xs : List (Fin 3 → ℝ)) (clip : Bool) : Prop where
  hmk : mkPath p.box pts p.sign p.step p.slope p.aux clip = some p
  hu0 : p.step.mem u0
  hlam : p.slope.mem lam
  hB : sr2DSmem p.box.B (sr2CS2_B t m bs)
  hhd : sr2DSmem p.box.hd (fun i => srBeta t (sr2CS2_H t) i)
  hpd : sr2DSmem p.box.pd (fun i => srBeta t (sr2CS2_P s t e) i)
  hCpt : p.box.C.lo = p.box.C.hi
  hCr : p.box.C.loVal = Cr
  hCr0 : 0 ≤ Cr
  hh : p.box.h.mem (sr2CS2_h s t e)
  hR : p.box.R.mem (sr2CS2_R s t e)
  hL : p.box.L.mem (sr2CS2_G t e / s 1 ^ 2)
  hs : sr2DSmem p.box.s (fun a => s a / s 1)
  ht : sr2DSmem p.box.t (fun a => t a / s 1)
  he : p.box.e.mem (e / s 1)
  hX : p.box.X.mem ((s 0 - s 2) / s 1)
  hs0 : ∀ i, 0 < s i
  he0 : 0 < e
  hes : ∀ i, e < s i
  hte : ∀ i, t i = 2 * s i - e
  hxs : sr2IvPts pts xs

variable {p : Path} {pts : List V3} {s t m : Fin 3 → ℝ} {e bs Cr u0 lam : ℝ}
  {xs : List (Fin 3 → ℝ)} {clip : Bool}

theorem Sr2BstCtx.ofCR (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip :=
  { hmk := by rw [(sr2IvB_mkPath_basic c.hmk).2.2.2.2.1]; exact c.hmk
    hu0 := c.hu0, hlam := c.hlam, hB := c.hB, hhd := c.hhd, hpd := c.hpd, hCpt := c.hCpt,
    hCr := c.hCr, hCr0 := c.hCr0, hh := c.hh, hR := c.hR, hL := c.hL, hs := c.hs, ht := c.ht,
    he := c.he, hX := c.hX, hs0 := c.hs0, he0 := c.he0, hes := c.hes, hte := c.hte,
    hxs := c.hxs }

theorem Sr2BstCtx.H (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.H (sr2CS2_hv t m bs) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).1

theorem Sr2BstCtx.P (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.P (sr2CS2_pv s t m e bs p.sign) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.1

theorem Sr2BstCtx.base (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.base (fun i => sr2CS2_B t m bs i + (p.sign : ℝ) * u0 * srBeta t (sr2CS2_P s t e) i) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.2.2

theorem Sr2BstCtx.C (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) : p.box.C.mem Cr := by
  rw [← c.hCr]; exact sr2IvB_mem_loVal c.hCpt

theorem Sr2BstCtx.verts (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope) :=
  (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.2.1

theorem Sr2BstCtx.pos (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) (v : ℝ)
    (hv0 : p.left.loVal ≤ v) (hv1 : v ≤ p.right.loVal) :
    0 < u0 + lam * v ∧ ∀ i, 0 < sr2CS2_N s t m e bs (p.sign : ℝ) u0 lam v i := by
  obtain ⟨h1, h2⟩ := sr2IvB_mkPath_pos c.hmk _ _ _ c.hB c.hhd c.hpd u0 lam c.hu0 c.hlam v hv0 hv1
  refine ⟨by linarith [mul_comm v lam], fun i => ?_⟩
  rw [sr2CR_N_eq]; exact h2 i

/-- `sr2CR_Tst_le` with a credit. -/
theorem sr2Bst_Tst_le {s t m x : Fin 3 → ℝ} {e bs Cr ε u0 lam v θ cr : ℝ} (hC0 : 0 ≤ Cr)
    {xs : List (Fin 3 → ℝ)} (hx : sr2IvHull xs x) :
    sr2Bst_Tst s t m x e bs Cr ε u0 lam v θ - cr ≤
      sr2Tstar Cr θ (sr2CS2_h s t e) cr
        (xs.map (sr2IvB_vr (sr2CS2_hv t m bs) (sr2CS2_pv s t m e bs ε) u0 lam)) v := by
  have h := sr2CR_Tst_le (s := s) (t := t) (m := m) (e := e) (bs := bs) (ε := ε) (u0 := u0)
    (lam := lam) (v := v) (θ := θ) hC0 hx
  simp only [sr2Tstar] at h ⊢
  linarith

/-- **Facts of a passing `boosted`.** -/
theorem sr2Bst_boosted_facts {p g : Path} {limit : SrIval} (hlim : g.aux = some limit)
    {lo hi gamma f' cr : SrIval} (h : p.boosted g [lo, hi] gamma = some (f', cr)) :
    ∃ f, p.horizontal [lo, hi] gamma = some f ∧ cr.lo = cr.hi ∧
      (f' = f ∨ (sq limit).hi < f.lo) := by
  cases hf : p.horizontal [lo, hi] gamma with
  | none =>
    exfalso
    have h' := h
    unfold Path.boosted at h'
    rw [hlim] at h'
    simp only [Option.bind_eq_bind, Option.bind_some, hf, Option.bind_none] at h'
    exact absurd h' (by simp)
  | some f =>
    refine ⟨f, rfl, ?_⟩
    simp only [Path.boosted, hlim, hf, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] at h
    rw [sr2IvB_hb_eq] at h
    simp only [List.map_cons, List.map_nil, List.headD_cons, List.foldl_cons, List.foldl_nil,
      min_self, max_self] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, Or.inl rfl⟩
    rename_i c1
    have hlt : (sq limit).hi < f.lo := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at c1
      exact c1.1
    refine ⟨?_, Or.inr hlt⟩
    obtain ⟨rt, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨zq, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨cq, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

/-- One sign with a credit: a passing `corners` and `dual` call. -/
theorem sr2Bst_sign (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {lo hi cI UI credit : SrIval} {cr : ℝ} (hcr : credit.mem cr)
    {thr : ℤ} {plus : Bool} {WI : V3} {sp : Spec}
    (hcor : corners p.box cI UI (ofQ thr 1000) plus p.alpha = some WI)
    (hdu : dual p credit lo hi WI sp = true)
    (hcpt : cI.lo = cI.hi) (hU1 : 1 ≤ UI.loVal) (hUpt : UI.lo = UI.hi)
    (hapt : p.alpha.lo = p.alpha.hi) (ha0 : 0 ≤ p.alpha.loVal)
    {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) (hl : p.left.loVal ≤ vlo)
    (hr : vhi ≤ p.right.loVal) {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) :
    ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK clip (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        cI.loVal UI.loVal p.alpha.loVal ((thr : ℝ) / 1000) plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs p.sign u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (sr2Bst_Tst s t m x e bs Cr p.sign u0 lam v θ - cr) := by
  have hs1 := c.hs0 1
  have hc : cI.mem cI.loVal := sr2IvB_mem_loVal hcpt
  have hc0 : 0 < cI.loVal := sr2IvB_corners_c_pos hcor _ hc
  have hd : (ofQ thr 1000).mem ((thr : ℝ) / 1000) := by
    have := sr2IvA_mem_ofQ (a := thr) (b := 1000) (by norm_num); push_cast at this; exact this
  obtain ⟨W, hWm, hW1, hcorner⟩ := sr2IvA_cornersK clip hcor (s := fun a => s a / s 1)
    (t := fun a => t a / s 1) c.hs c.ht c.he c.hX
    (fun i => by rw [c.hte i]; ring)
    (fun i => div_lt_div_of_pos_right (c.hes i) hs1) (div_self hs1.ne') hc hcpt hc0
    (sr2IvB_mem_loVal hUpt) hU1 (sr2IvB_mem_loVal hapt) ha0 hd
  have hwpos := sr2IvA_dual_wpos hdu c.hB c.hhd
  have hvs := sr2IvB_mkPath_verts c.hmk _ _ c.H c.P u0 lam c.hu0 c.hlam xs c.hxs
  obtain ⟨-, hNl⟩ := c.pos vlo hl (hv0.trans (hv1.trans hr))
  obtain ⟨-, hNh⟩ := c.pos vhi ((hl.trans hv0).trans hv1) hr
  rw [sr2CR_N_eq] at hNl hNh
  have hTs := fun θ => sr2Bst_Tst_le (s := s) (t := t) (m := m) (e := e) (bs := bs)
    (ε := (p.sign : ℝ)) (u0 := u0) (lam := lam) (v := v) (θ := θ) (cr := cr) c.hCr0 hx
  refine ⟨W, (sp.theta : ℝ) / unitZ, hW1, hcorner, hwpos, ?_⟩
  rw [sr2CR_N_eq]
  cases sp with
  | direct th v0 v1 v2 =>
    left
    intro y hy hMy hwy
    exact sr2IvA_dual_direct hdu hWm c.hB c.hhd c.hpd c.base c.hlam c.C c.hCr0 c.hh hcr hvs hlo
      hhi hNl hNh hv0 hv1 hy hMy (hwy.trans (hTs _))
  | inter th u0' u1 u2 w0 w1 w2 =>
    right
    intro y hy hMy hNy
    exact sr2IvA_dual_inter hdu hWm c.hB c.hhd c.hpd c.base c.hlam c.C c.hCr0 c.hh hcr hvs hlo
      hhi hv0 hv1 hy hMy (hNy.trans (hTs _))

/-- **`horizontal`** (main path) in the form of `Sr2BstMainLeaf`, with `b₂` explicit. -/
theorem sr2Bst_hor (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) (haux : p.aux = none)
    {x : Fin 3 → ℝ} (hx : sr2IvHull xs x) {lo hi f : SrIval} {gam : ℤ}
    (h : p.horizontal [lo, hi] (ofQ gam unitZ) = some f) {w1 w2 v : ℝ} (hw1 : lo.mem w1)
    (hw2 : hi.mem w2) (hv1 : w1 ≤ v) (hv2 : v ≤ w2) :
    0 ≤ (sr2IvB_hb p (ofQ gam unitZ)).loVal ∧
      (∀ i, (gam : ℝ) / unitZ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs p.sign i ≤
        (sr2IvB_hb p (ofQ gam unitZ)).loVal) ∧
      f.loVal * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
        (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs p.sign) x -
          (gam : ℝ) / unitZ * sr2Dot (sr2CS2_hv t m bs) x +
          (sr2IvB_hb p (ofQ gam unitZ)).loVal *
            (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs p.sign) x +
            v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs p.sign) x))) +
          (gam : ℝ) / unitZ * sr2CS2_h s t e * v) / (u0 + lam * v)) := by
  have hγ := sr2IvA_theta_mem gam
  have hs1 := c.hs0 1
  have hG : 0 < sr2CS2_G t e := by
    have ht0 : ∀ i, 0 < t i := fun i => by rw [c.hte i]; linarith [c.hes i, c.hs0 i]
    simp only [sr2CS2_G]; have := c.he0; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  obtain ⟨hb0, hbi, -, hfle⟩ := sr2IvB_horizontal haux h c.verts _ _ c.H c.P u0 lam
    ((gam : ℝ) / unitZ) Cr _ _ _ c.hu0 c.hlam hγ c.hCpt c.hCr0 c.hCr.ge c.hh c.hR c.hL
    (by positivity) xs c.hxs w1 w2 hw1 hw2 v hv1 hv2 x hx
  refine ⟨hb0, hbi, ?_⟩
  simp only [sr2IvA, sr2IvZ] at hfle
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hfle
  linarith

/-- The angular/dual part of a `leaf4` leaf, for any passing `leafOK` with credit `credit`. -/
theorem sr2Bst_leafOK (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {credit lo hi f : SrIval} {cr : ℝ} (hcr : credit.mem cr) {thr : ℤ}
    {sm sp : Spec} (h : leafOK p credit lo hi f thr sm sp = true)
    {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) (hl : p.left.loVal ≤ vlo)
    (hr : vhi ≤ p.right.loVal) {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) :
    Sr2BstAng s t m x e bs Cr p.sign u0 lam v f.loVal cr := by
  unfold leafOK at h
  cases hang : p.angles f with
  | none => simp [hang] at h
  | some cr' =>
    obtain ⟨cI, UI⟩ := cr'
    simp only [hang, Bool.and_eq_true, decide_eq_true_eq] at h
    have hm := h.2.1
    have hp := h.2.2
    have hs1 := c.hs0 1
    have hsa := (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.1
    obtain ⟨a1, hf0, -, hcpt, a2, hUpt, a3, hU1, hapt, ha0, a4⟩ :=
      sr2CR_anglesK hsa hang (fun a => s a / s 1) c.hs.1 c.hs.2.2 (div_self hs1.ne')
    obtain ⟨b1, b2', b3, b4⟩ := sr2CR_ang_scale clip s hs1 f.loVal cI.loVal UI.loVal
      p.alpha.loVal a1 a2 a3 a4
    have hc0 : ∀ {pl : Bool} {WI : V3},
        corners p.box cI UI (ofQ thr 1000) pl p.alpha = some WI → 0 < cI.loVal :=
      fun hcor => sr2IvB_corners_c_pos hcor _ (sr2IvB_mem_loVal hcpt)
    cases hcm : corners p.box cI UI (ofQ thr 1000) false p.alpha with
    | none => simp [hcm] at hm
    | some Wm =>
    cases hcp : corners p.box cI UI (ofQ thr 1000) true p.alpha with
    | none => simp [hcp] at hp
    | some Wp =>
    simp only [hcm] at hm
    simp only [hcp] at hp
    refine ⟨clip, cI.loVal, UI.loVal, p.alpha.loVal, (thr : ℝ) / 1000, hf0.le, b1, hc0 hcm, b2', b3,
      ha0, b4, fun plus => ?_⟩
    cases plus with
    | false => exact sr2Bst_sign c hx hcr hcm hm hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1
    | true => exact sr2Bst_sign c hx hcr hcp hp hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1

theorem sr2Bst_mid {lo hi : SrIval} {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) :
    (divN (add lo hi) 2).mem ((vlo + vhi) / 2) := by
  have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add hlo hhi); push_cast at this
  exact this

/-- **A guide interval trace** (`aux = some limit`, slope 0): every `v` of `[vlo, vhi]` has a
guide leaf certificate. -/
theorem sr2Bst_guideInterval (c : Sr2BstCtx p pts s t m e bs Cr u0 0 xs clip) {limit : SrIval}
    (haux : p.aux = some limit) {Z : ℝ} (hZ : limit.mem Z) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) :
    ∀ (tr : Trace) (lo hi : SrIval) (depth : ℕ) (vlo vhi : ℝ),
      checkInterval p none lo hi tr depth = true → lo.mem vlo → hi.mem vhi → vlo ≤ vhi →
      p.left.loVal ≤ vlo → vhi ≤ p.right.loVal → ∀ v, vlo ≤ v → v ≤ vhi →
      Sr2BstGuideLeaf s t m x e bs Cr p.sign u0 Z v := by
  intro tr
  induction tr with
  | split l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    have h1 := h.2.1
    have h2 := h.2.2
    have hmid := sr2Bst_mid hlo hhi
    rcases le_total v ((vlo + vhi) / 2) with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hmid (by linarith) hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hmid hhi (by linarith) (by linarith) hr v hv hv1
  | cut k l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨-, hk⟩, hlh⟩, h1, h2⟩ := h
    obtain ⟨vm, hm, hm0, hm1⟩ := sr2CR_cutPt_mem k hlo hhi hlh hk
    rcases le_total v vm with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hm hm0 hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hm hhi hm1 (by linarith) hr v hv hv1
  | leaf1 gam =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some, decide_eq_true_eq] at h
      have h1 : 1 < f.loVal := by
        rw [loVal, one_lt_div srTick_real_pos]; exact_mod_cast h
      exact ⟨f.loVal, sr2IvB_horizontal_aux haux hf Z hZ, Or.inl h1⟩
  | leaf4 gam thr sm sp =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some] at h
      have hcr : (ofI 0).mem (0 : ℝ) := by
        have := sr2IvA_mem_ofI 0; push_cast at this; exact this
      exact ⟨f.loVal, sr2IvB_horizontal_aux haux hf Z hZ,
        Or.inr (sr2Bst_leafOK c hx hcr h hlo hhi hl hr hv0 hv1)⟩

/-- **A main interval trace against the guide** (`boosted`): every `v` of `[vlo, vhi]` has a
boosted main leaf certificate. -/
theorem sr2Bst_mainInterval (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) (haux : p.aux = none)
    {g : Path} {limit : SrIval} (hlim : g.aux = some limit) {U0 Z : ℝ} (hU0 : g.step.mem U0)
    (hU0lo : 0 ≤ g.step.lo) (hU0p : 0 < U0) (hZ : limit.mem Z) (hZ0 : 0 < Z)
    {x : Fin 3 → ℝ} (hx : sr2IvHull xs x) :
    ∀ (tr : Trace) (lo hi : SrIval) (depth : ℕ) (vlo vhi : ℝ),
      checkInterval p (some g) lo hi tr depth = true → lo.mem vlo → hi.mem vhi → vlo ≤ vhi →
      p.left.loVal ≤ vlo → vhi ≤ p.right.loVal → ∀ v, vlo ≤ v → v ≤ vhi →
      Sr2BstMainLeaf s t m x e bs Cr p.sign u0 lam U0 Z v := by
  have hs1 := c.hs0 1
  have hG : 0 < sr2CS2_G t e := by
    have ht0 : ∀ i, 0 < t i := fun i => by rw [c.hte i]; linarith [c.hes i, c.hs0 i]
    simp only [sr2CS2_G]; have := c.he0; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  have hD : 0 < sr2CS2_G t e / s 1 ^ 2 := by positivity
  -- common part of both leaf kinds
  have key : ∀ (gam : ℤ) (lo hi f' cr : SrIval) (vlo vhi : ℝ),
      p.boosted g [lo, hi] (ofQ gam unitZ) = some (f', cr) → 0 < f'.lo →
      lo.mem vlo → hi.mem vhi → ∀ v, vlo ≤ v → v ≤ vhi →
      cr.lo = cr.hi ∧
      ∃ (γ b2 f : ℝ), 0 ≤ b2 ∧
        (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs p.sign i ≤ b2) ∧ 0 < f ∧
        f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
          (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs p.sign) x -
            γ * sr2Dot (sr2CS2_hv t m bs) x +
            b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs p.sign) x +
              v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs p.sign) x))) +
            γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
        (∀ z r a tt r0 : ℝ, 0 < z → z ≤ 1 → 0 < r → r ≤ (u0 + lam * v) * z →
          sr2CS2_G t e / s 1 ^ 2 * a = z * r →
          sr2CS2_G t e / s 1 ^ 2 * tt = ((u0 + lam * v) * z - r) * r →
          U0 * z - sr2CS2_G t e / s 1 ^ 2 * tt / r ≤ r0 → r0 ≤ U0 * Z →
          (u0 + lam * v) * f / (sr2CS2_G t e / s 1 ^ 2) + b2 * tt ≤ a →
            f'.loVal ≤ z ^ 2 ∧ cr.loVal ≤ tt) := by
    intro gam lo hi f' cr vlo vhi hb hf'0 hlo hhi v hv0 hv1
    obtain ⟨f, hf, hcrpt, hor⟩ := sr2Bst_boosted_facts hlim hb
    have hfpos : 0 < f.lo := by
      rcases hor with rfl | hlt
      · exact hf'0
      · have h1 := (mem_sq hZ).2
        have h2 : (0 : ℝ) ≤ (sq limit).hi :=
          le_trans (mul_nonneg (sq_nonneg Z) srTick_real_pos.le) h1
        have : (0 : ℝ) < f.lo := lt_of_le_of_lt h2 (by exact_mod_cast hlt)
        exact_mod_cast this
    obtain ⟨hb0, hbi, hbd⟩ := sr2Bst_hor c haux hx hf hlo hhi hv0 hv1
    refine ⟨hcrpt, (gam : ℝ) / unitZ, _, f.loVal, hb0, hbi,
      div_pos (by exact_mod_cast hfpos) srTick_real_pos, hbd, ?_⟩
    intro z r a tt r0 hz0 hz1 hr0 hruz h9a h9t h10l h10r hbasic
    exact sr2IvB_boosted haux hlim hf hb u0 lam c.hu0 c.hlam U0 Z _ hU0 hU0lo hU0p hZ hZ0 c.hL hD
      vlo vhi v hlo hhi hv0 hv1 z r a tt r0 hz0 hz1 hr0 hruz h9a h9t h10l h10r hbasic
  intro tr
  induction tr with
  | split l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    have h1 := h.2.1
    have h2 := h.2.2
    have hmid := sr2Bst_mid hlo hhi
    rcases le_total v ((vlo + vhi) / 2) with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hmid (by linarith) hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hmid hhi (by linarith) (by linarith) hr v hv hv1
  | cut k l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨-, hk⟩, hlh⟩, h1, h2⟩ := h
    obtain ⟨vm, hm, hm0, hm1⟩ := sr2CR_cutPt_mem k hlo hhi hlh hk
    rcases le_total v vm with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hm hm0 hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hm hhi hm1 (by linarith) hr v hv hv1
  | leaf1 gam =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hb : p.boosted g [lo, hi] (ofQ gam unitZ) with
    | none => simp [hb] at h
    | some fc =>
      obtain ⟨f', cr⟩ := fc
      simp only [hb, decide_eq_true_eq] at h
      have h0 : 0 < f'.lo := lt_trans srTick_pos h
      obtain ⟨-, γ, b2, f, hb0, hbi, hf0, hbd, himp⟩ :=
        key gam lo hi f' cr vlo vhi hb h0 hlo hhi v hv0 hv1
      have h1 : 1 < f'.loVal := by
        rw [loVal, one_lt_div srTick_real_pos]; exact_mod_cast h
      exact ⟨γ, b2, f, f'.loVal, cr.loVal, hb0, hbi, hf0, hbd, himp, Or.inl h1⟩
  | leaf4 gam thr sm sp =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hb : p.boosted g [lo, hi] (ofQ gam unitZ) with
    | none => simp [hb] at h
    | some fc =>
      obtain ⟨f', cr⟩ := fc
      simp only [hb] at h
      have h0 : 0 < f'.lo := by
        unfold leafOK at h
        cases hang : p.angles f' with
        | none => simp [hang] at h
        | some q =>
          unfold Path.angles at hang
          by_contra hc
          simp [hc] at hang
      obtain ⟨hcrpt, γ, b2, f, hb0, hbi, hf0, hbd, himp⟩ :=
        key gam lo hi f' cr vlo vhi hb h0 hlo hhi v hv0 hv1
      exact ⟨γ, b2, f, f'.loVal, cr.loVal, hb0, hbi, hf0, hbd, himp,
        Or.inr (sr2Bst_leafOK c hx (sr2IvB_mem_loVal hcrpt) h hlo hhi hl hr hv0 hv1)⟩

end Sr2BstBox

end Modular
end APSPResearch
