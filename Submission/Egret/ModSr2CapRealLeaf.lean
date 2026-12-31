/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapRealLeaf of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapRealBase
import Submission.Egret.ModSr2CapIvBHor
import Submission.Egret.ModSr2CapIvBAng
import Submission.Egret.ModSr2CapIvAReal
import Submission.Egret.ModSr2CapIvADual
import Submission.Egret.ModSr2CapBoostDefs
set_option maxHeartbeats 1800000

/-!
# the cap checker cap composition, item 1 (part 2): ordinary leaves (ModSr2CapRealLeaf)

For a main path `p` of a plain sector group (`mkPath … none = some p`) whose box reals are
enclosed as recorded by `Sr2CRCtx` (actual units: `B = β(m)/b_*`, `hd = β(H_*)`, `pd = β(P_*)`,
`C` a point of value `Cr ≥ 0`, `h, R`, `L = G/s₁²`, box sides `s/s₁, t/s₁, e/s₁, X`), and a hull
point `x` of the real vertices:

* `sr2CR_hor`: `horizontal` gives bound (4) in the form of `Sr2BstOrdLeaf`;
* `sr2CR_sign`: one passing `corners` + `dual` call gives `W`, `θ` with (7), `w > 0` and the
  exclusion `Sr2CS2Excl` at cost `T*(v) − 0` (`sr2Bst_Tst`);
* `sr2CR_interval`: `checkInterval p none lo hi tr d = true` gives `Sr2BstOrdLeaf` at every
  `v ∈ [vlo, vhi] ⊆ [left, right]` (`leaf1`: `f > 1`; `leaf4`: the angular/dual data).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2CRLeaf

/-- The real data of a main path (see the module doc). -/
structure Sr2CRCtx (p : Path) (pts : List V3) (s t m : Fin 3 → ℝ) (e bs Cr u0 lam : ℝ)
    (xs : List (Fin 3 → ℝ)) (clip : Bool) : Prop where
  hmk : mkPath p.box pts p.sign p.step p.slope none clip = some p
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

theorem Sr2CRCtx.H (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.H (sr2CS2_hv t m bs) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).1

theorem Sr2CRCtx.P (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.P (sr2CS2_pv s t m e bs p.sign) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.1

theorem Sr2CRCtx.base (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.base (fun i => sr2CS2_B t m bs i + (p.sign : ℝ) * u0 * srBeta t (sr2CS2_P s t e) i) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.2.2

theorem Sr2CRCtx.C (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) : p.box.C.mem Cr := by
  rw [← c.hCr]; exact sr2IvB_mem_loVal c.hCpt

theorem Sr2CRCtx.verts (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope) :=
  (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.2.1

theorem sr2CR_N_eq (s t m : Fin 3 → ℝ) (e bs : ℝ) (sg : ℤ) (u0 lam v : ℝ) :
    sr2CS2_N s t m e bs (sg : ℝ) u0 lam v =
      sr2IvA_N (fun i => sr2CS2_B t m bs i + (sg : ℝ) * u0 * srBeta t (sr2CS2_P s t e) i)
        (fun i => srBeta t (sr2CS2_H t) i) (fun i => srBeta t (sr2CS2_P s t e) i) sg lam v := by
  funext i; simp only [sr2CS2_N, sr2IvA_N]; ring

/-- Positivity of `u` and `N` on `[left, right]`. -/
theorem Sr2CRCtx.pos (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) (v : ℝ)
    (hv0 : p.left.loVal ≤ v) (hv1 : v ≤ p.right.loVal) :
    0 < u0 + lam * v ∧ ∀ i, 0 < sr2CS2_N s t m e bs (p.sign : ℝ) u0 lam v i := by
  obtain ⟨h1, h2⟩ := sr2IvB_mkPath_pos c.hmk _ _ _ c.hB c.hhd c.hpd u0 lam c.hu0 c.hlam v hv0 hv1
  refine ⟨by linarith [mul_comm v lam], fun i => ?_⟩
  rw [sr2CR_N_eq]; exact h2 i

/-! ## Lists and `foldr max 0` -/

theorem sr2CR_foldr_ge : ∀ (l : List ℝ) (a : ℝ), a ∈ l → a ≤ l.foldr max 0
  | [], _, h => by simp at h
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (sr2CR_foldr_ge l a h).trans (le_max_right _ _)

theorem sr2CR_foldr_nonneg : ∀ (l : List ℝ), 0 ≤ l.foldr max 0
  | [] => le_rfl
  | b :: l => by simp only [List.foldr_cons]; exact (sr2CR_foldr_nonneg l).trans (le_max_right _ _)

/-- The cost of `Sr2BstAng` is below the checker's `T*` (the vertex maximum). -/
theorem sr2CR_Tst_le {s t m x : Fin 3 → ℝ} {e bs Cr ε u0 lam v θ : ℝ} (hC0 : 0 ≤ Cr)
    {xs : List (Fin 3 → ℝ)} (hx : sr2IvHull xs x) :
    sr2Bst_Tst s t m x e bs Cr ε u0 lam v θ - 0 ≤
      sr2Tstar Cr θ (sr2CS2_h s t e) 0
        (xs.map (sr2IvB_vr (sr2CS2_hv t m bs) (sr2CS2_pv s t m e bs ε) u0 lam)) v := by
  set H := sr2CS2_hv t m bs
  set P := sr2CS2_pv s t m e bs ε
  set M := ((xs.map (sr2IvB_vr H P u0 lam)).map fun x => x.1 + v * x.2.1 + θ * x.2.2).foldr max 0
  set c : Fin 3 → ℝ := fun i => 1 + u0 * P i + v * (H i + lam * P i) + θ * H i
  have hlin : ∀ y : Fin 3 → ℝ, sr2Bst_AZ s t m y e bs ε u0 lam v + θ * sr2Dot H y = sr2Dot c y := by
    intro y; simp only [sr2Bst_AZ, sr2Dot, c, H, P]; ring
  have hvy : ∀ y ∈ xs, sr2Dot c y ≤ M := by
    intro y hy
    refine le_of_eq_of_le ?_ (sr2CR_foldr_ge _ _ (List.mem_map.mpr
      ⟨sr2IvB_vr H P u0 lam y, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩))
    simp only [sr2IvB_vr, sr2IvA, sr2IvZ, sr2Dot, c]; ring
  have hxM : sr2Dot c x ≤ M := hx c M hvy
  have hM0 : 0 ≤ M := sr2CR_foldr_nonneg _
  have hmax : max 0 (sr2Bst_AZ s t m x e bs ε u0 lam v + θ * sr2Dot H x) ≤ M := by
    rw [hlin]; exact max_le hM0 hxM
  have := mul_le_mul_of_nonneg_left hmax hC0
  simp only [sr2Tstar, sr2Bst_Tst]
  change Cr * max 0 (sr2Bst_AZ s t m x e bs ε u0 lam v + θ * sr2Dot H x) -
    θ * sr2CS2_h s t e * v - 0 ≤ Cr * M - θ * sr2CS2_h s t e * v - 0
  linarith

/-! ## Bound (4) -/

/-- **`horizontal`** in the form of `Sr2BstOrdLeaf`. -/
theorem sr2CR_hor (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {lo hi f : SrIval} {gam : ℤ}
    (h : p.horizontal [lo, hi] (ofQ gam unitZ) = some f) {w1 w2 v : ℝ} (hw1 : lo.mem w1)
    (hw2 : hi.mem w2) (hv1 : w1 ≤ v) (hv2 : v ≤ w2) :
    ∃ b2 : ℝ, 0 ≤ b2 ∧
      (∀ i, (gam : ℝ) / unitZ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs p.sign i ≤ b2) ∧
      f.loVal * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
        (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs p.sign) x -
          (gam : ℝ) / unitZ * sr2Dot (sr2CS2_hv t m bs) x +
          b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs p.sign) x +
            v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs p.sign) x))) +
          (gam : ℝ) / unitZ * sr2CS2_h s t e * v) / (u0 + lam * v)) := by
  have hb := sr2IvB_mkPath_basic c.hmk
  have hγ := sr2IvA_theta_mem gam
  have hs1 := c.hs0 1
  have hG : 0 < sr2CS2_G t e := by
    have ht0 : ∀ i, 0 < t i := fun i => by rw [c.hte i]; linarith [c.hes i, c.hs0 i]
    simp only [sr2CS2_G]; have := c.he0; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  obtain ⟨hb0, hbi, -, hfle⟩ := sr2IvB_horizontal hb.2.2.2.2.1 h c.verts _ _ c.H c.P u0 lam
    ((gam : ℝ) / unitZ) Cr _ _ _ c.hu0 c.hlam hγ c.hCpt c.hCr0 c.hCr.ge c.hh c.hR c.hL
    (by positivity) xs c.hxs w1 w2 hw1 hw2 v hv1 hv2 x hx
  refine ⟨_, hb0, hbi, ?_⟩
  simp only [sr2IvA, sr2IvZ] at hfle
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hfle
  linarith

/-! ## Angular data -/

/-! ## `angles` with the `sum_clip` flag -/

/-- **Soundness of `angles`** for a path built with `setAnglesK k` (box units `s 1 = 1`), in the
shape of `sr2CS2_m`, `sr2CS2_I`, `sr2CS2_Ip k`, `sr2CS2_bp k`. -/
theorem sr2CR_anglesK {k : Bool} {p : Path} {f c ratio : SrIval}
    (hsa : setAnglesK k p.box = some (p.factor, p.lowerB, p.alpha))
    (h : p.angles f = some (c, ratio)) (s : Fin 3 → ℝ) (hs0 : p.box.s0.mem (s 0))
    (hs2 : p.box.s2.mem (s 2)) (hs1 : s 1 = 1) :
    s 1 < 2 * sr2CS2_m s ∧ 0 < f.loVal ∧ f.loVal ≤ 1 ∧ c.lo = c.hi ∧
    c.loVal ≤ Real.sqrt f.loVal * sr2CS2_bp k s f.loVal ∧ ratio.lo = ratio.hi ∧
    1 / (sr2CS2_bp k s f.loVal * sr2CS2_I s) ≤ ratio.loVal ∧ 1 ≤ ratio.loVal ∧
    p.alpha.lo = p.alpha.hi ∧ 0 ≤ p.alpha.loVal ∧ p.alpha.loVal ≤ sr2CS2_Ip k s ^ 2 / 6 := by
  cases k with
  | false => exact sr2IvB_angles hsa h s hs0 hs2 hs1
  | true =>
    change setAnglesClip p.box = some (p.factor, p.lowerB, p.alpha) at hsa
    have hmd : sr2CS2_m s = min (s 0) (s 2) - 724 / 1000 := by
      simp only [sr2CS2_m, hs1, mul_one]
    obtain ⟨hm2, hI0, hI1, hfpt, hfI, hSg1, hapt, ha0, haI, hlbpt, hlbI⟩ :=
      sr2IvB_setAnglesClip hsa (s 0) (s 2) hs0 hs2 (sr2CS2_m s) hmd.ge
    have eI : sr2CS2_I s = Real.sqrt (1 - 1 / (4 * sr2CS2_m s ^ 2)) := by
      simp only [sr2CS2_I, hs1, one_pow]
    have eIp : sr2CS2_Ip true s = Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) := by
      simp only [sr2CS2_Ip, sr2CS2_Is, hs1, one_pow, mul_one]
    have hIp0 : 0 < Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) := by
      apply Real.sqrt_pos.mpr
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith
    have hIp1 : Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : 0 ≤ 1 / (s 0 + s 2 - 724 / 1000) ^ 2 := by positivity
      linarith
    obtain ⟨hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1⟩ :=
      sr2IvB_angles_core h _ _ hI0 hI1 hIp0 hIp1 hlbpt hlbI hfpt hfI
    have hbp : sr2CS2_bp true s f.loVal =
        2 * Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) / Real.pi * (1 + f.loVal / 6) := by
      simp only [sr2CS2_bp, eIp]
    rw [hbp, eI, eIp]
    exact ⟨by rw [hs1]; linarith, hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1, hapt, ha0, haI⟩

/-- The box-unit angular facts of `angles` give those of `Sr2BstAng` (scale invariance). -/
theorem sr2CR_ang_scale (k : Bool) (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (f c U α : ℝ)
    (h1 : (fun a => s a / s 1) 1 < 2 * sr2CS2_m (fun a => s a / s 1))
    (h2 : c ≤ Real.sqrt f * sr2CS2_bp k (fun a => s a / s 1) f)
    (h3 : 1 / (sr2CS2_bp k (fun a => s a / s 1) f * sr2CS2_I (fun a => s a / s 1)) ≤ U)
    (h4 : α ≤ sr2CS2_Ip k (fun a => s a / s 1) ^ 2 / 6) :
    s 1 < 2 * sr2CS2_m s ∧ c ≤ Real.sqrt f * sr2CS2_bp k s f ∧
      1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U ∧ α ≤ sr2CS2_Ip k s ^ 2 / 6 := by
  rw [sr2CR_m_scale s hs1] at h1
  simp only [div_self hs1.ne'] at h1
  have h1' : s 1 < 2 * sr2CS2_m s := by
    rw [mul_div_assoc', lt_div_iff₀ hs1] at h1
    linarith
  have hm : 0 < sr2CS2_m s := by linarith
  rw [sr2CR_bp_scale k s f hs1 hm] at h2 h3
  rw [sr2CR_I_scale s hs1 hm] at h3
  rw [sr2CR_Ip_scale k s hs1 hm] at h4
  exact ⟨h1', h2, h3, h4⟩

/-- One sign: a passing `corners` and `dual` call. -/
theorem sr2CR_sign (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {lo hi cI UI : SrIval} {thr : ℤ} {plus : Bool} {WI : V3} {sp : Spec}
    (hcor : corners p.box cI UI (ofQ thr 1000) plus p.alpha = some WI)
    (hdu : dual p (ofI 0) lo hi WI sp = true)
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
        (sr2Bst_Tst s t m x e bs Cr p.sign u0 lam v θ - 0) := by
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
  have hcr : (ofI 0).mem (0 : ℝ) := by
    have := sr2IvA_mem_ofI 0; push_cast at this; exact this
  have hvs := sr2IvB_mkPath_verts c.hmk _ _ c.H c.P u0 lam c.hu0 c.hlam xs c.hxs
  obtain ⟨-, hNl⟩ := c.pos vlo hl (hv0.trans (hv1.trans hr))
  obtain ⟨-, hNh⟩ := c.pos vhi ((hl.trans hv0).trans hv1) hr
  rw [sr2CR_N_eq] at hNl hNh
  have hTs := fun θ => sr2CR_Tst_le (s := s) (t := t) (m := m) (e := e) (bs := bs)
    (ε := (p.sign : ℝ)) (u0 := u0) (lam := lam) (v := v) (θ := θ) c.hCr0 hx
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

/-! ## The interval trace -/

/-- The split point of a `cut` node lies between the two ends (CERTOPT SPLIT_SPEC): only
`lo.hi ≤ hi.lo` and `k ≤ 1024` are used. -/
theorem sr2CR_cutPt_mem {lo hi : SrIval} {vlo vhi : ℝ} (k : ℕ) (hlo : lo.mem vlo)
    (hhi : hi.mem vhi) (h : lo.hi ≤ hi.lo) (hk : k < 1024) :
    ∃ vm, (cutPt lo hi k).mem vm ∧ vlo ≤ vm ∧ vm ≤ vhi := by
  have key : lo.hi ≤ lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 ∧
      lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 ≤ hi.lo := by
    have hn : 0 ≤ (hi.lo - lo.hi) * (k : ℤ) := mul_nonneg (by omega) (by positivity)
    have hn1 : (hi.lo - lo.hi) * (k : ℤ) ≤ (hi.lo - lo.hi) * 1024 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) (by omega)
    generalize (hi.lo - lo.hi) * (k : ℤ) = n at hn hn1 ⊢
    omega
  obtain ⟨k1, k2⟩ := key
  refine ⟨((lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 : ℤ) : ℝ) / srTick, sr2IvA_mem_pt _, ?_, ?_⟩
  · rw [le_div_iff₀ sr2IvA_T]
    have : ((lo.hi : ℤ) : ℝ) ≤ ((lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 : ℤ) : ℝ) := by
      exact_mod_cast k1
    linarith [hlo.2]
  · rw [div_le_iff₀ sr2IvA_T]
    have : ((lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 : ℤ) : ℝ) ≤ ((hi.lo : ℤ) : ℝ) := by
      exact_mod_cast k2
    linarith [hhi.1]

/-- **An ordinary interval trace** (Python `interval`, `guide = None`): every `v` of
`[vlo, vhi] ⊆ [left, right]` has an ordinary leaf certificate. -/
theorem sr2CR_interval (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) :
    ∀ (tr : Trace) (lo hi : SrIval) (depth : ℕ) (vlo vhi : ℝ),
      checkInterval p none lo hi tr depth = true → lo.mem vlo → hi.mem vhi → vlo ≤ vhi →
      p.left.loVal ≤ vlo → vhi ≤ p.right.loVal → ∀ v, vlo ≤ v → v ≤ vhi →
      Sr2BstOrdLeaf s t m x e bs Cr p.sign u0 lam v := by
  intro tr
  induction tr with
  | split l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    have h1 := h.2.1
    have h2 := h.2.2
    have hmid : (divN (add lo hi) 2).mem ((vlo + vhi) / 2) := by
      have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add hlo hhi); push_cast at this
      exact this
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
      obtain ⟨b2, hb0, hbi, hbd⟩ := sr2CR_hor c hx hf hlo hhi hv0 hv1
      have h1 : 1 < f.loVal := by
        rw [loVal, one_lt_div srTick_real_pos]; exact_mod_cast h
      exact ⟨_, b2, f.loVal, hb0, hbi, by linarith, hbd, Or.inl h1⟩
  | leaf4 gam thr sm sp =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some] at h
      obtain ⟨b2, hb0, hbi, hbd⟩ := sr2CR_hor c hx hf hlo hhi hv0 hv1
      unfold leafOK at h
      cases hang : p.angles f with
      | none => simp [hang] at h
      | some cr =>
        obtain ⟨cI, UI⟩ := cr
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
        refine ⟨_, b2, f.loVal, hb0, hbi, hf0, hbd, Or.inr ⟨clip, cI.loVal, UI.loVal, p.alpha.loVal,
          (thr : ℝ) / 1000, hf0.le, b1, hc0 hcm, b2', b3, ha0, b4, fun plus => ?_⟩⟩
        cases plus with
        | false => exact sr2CR_sign c hx hcm hm hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1
        | true => exact sr2CR_sign c hx hcp hp hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1

end Sr2CRLeaf

end Modular
end APSPResearch
