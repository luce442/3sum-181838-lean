/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostReal of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapReal
import Submission.Egret.ModSr2CapBoostBox
set_option maxHeartbeats 1800000

/-!
# Cap item 2: radial groups, box → real paths (ModSr2CapBoostReal)

* `sr2Bst_path_core`: a **radial** sector group certified by `checkGroup` at a real box enclosing
  `z` gives, for every `x` with `ω·x` in the hull of the group's region, the boosted path
  certificate `Sr2CapPathBoostReal s t m x e b_* Cr` (`Cr = sr2CR_Cr box du dv`), with the guide
  path (step `gu/1000`, slope 0, limit `Z = gz/1000`) and the main path of the group;
* `sr2Bst_radial`: the node form (`boxAt gs C = some B`, `z = C.zpt u`), the body of CapFinal's
  `Sr2CFRadialOK` (same argument order).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2BstReal

/-- A path context with `left ≤ 0 ≤ right` and a leaf property on `[left, right]` gives the path
certificate `Sr2BstPath` (vertex tests from `mkPath`). -/
theorem sr2Bst_pathOf {p : Path} {pts : List V3} {s t m : Fin 3 → ℝ} {e bs Cr u0 lam : ℝ}
    {xs : List (Fin 3 → ℝ)} {clip : Bool} (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip)
    {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) (hl0 : p.left.loVal ≤ 0) (hr0 : 0 ≤ p.right.loVal)
    {Leaf : ℝ → Prop} (hleaf : ∀ v, p.left.loVal ≤ v → v ≤ p.right.loVal → Leaf v) :
    Sr2BstPath s t m x e bs Cr p.sign u0 lam Leaf := by
  have hH := c.H
  have hP := c.P
  obtain ⟨hM0, hMi, hvm⟩ := sr2IvB_mkPath_vminus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs
    c.hxs
  obtain ⟨hr0', hri, hvp⟩ := sr2IvB_mkPath_vplus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs
    c.hxs
  refine ⟨p.left.loVal, p.right.loVal, _, _, hl0, hr0, hM0, hr0', hMi, hri, hvm x hx, hvp x hx,
    fun v hv => ?_⟩
  obtain ⟨hu, hN⟩ := c.pos v hv.1 hv.2
  exact ⟨hu, hN, hleaf v hv.1 hv.2⟩

/-- **A radial group certified by `checkGroup`** gives the boosted path certificate. -/
theorem sr2Bst_path_core {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a)
    (hCpt : B.C.lo = B.C.hi) (hCpos : 0 < B.C.lo) (hhpos : 0 < B.h.lo) (hRpos : 0 < B.R.lo)
    (hS1 : B.s1.lo = srTick ∧ B.s1.hi = srTick)
    (st : Settings) (hcuts : 2 ≤ st.cuts.length) (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (gu gz : ℤ) (t1 t2 : Trace)
    (hchk : checkGroup st B side a' b' un (.radial gu gz t1 t2) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om z τ st.du st.dv i * x i)) :
    Sr2CapPathBoostReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z τ st.du st.dv) x (sr2GI_e z)
      (sr2CR_bs z τ) (sr2CR_Cr B st.du st.dv) := by
  set s := sr2GI_s z with hsdef
  set t := sr2GI_t z with htdef
  set e := sr2GI_e z with hedef
  set m := sr2CR_m z τ st.du st.dv with hmdef
  set bs := sr2CR_bs z τ with hbsdef
  set Cr := sr2CR_Cr B st.du st.dv with hCrdef
  set om := sr2CR_om z τ st.du st.dv with homdef
  have A := sr2GI_at z hz0 hz1 hz2
  have hs0 : ∀ i, 0 < s i := A.s_pos
  have hs1 := hs0 1
  simp only [checkGroup] at hchk
  generalize hsg : (1 - 2 * (side : ℤ)) = sg at hchk hx
  cases htan : tangent B st.du st.dv (region st.cuts sg a' b') with
  | none => simp [htan] at hchk
  | some bp =>
  obtain ⟨sbox, pts⟩ := bp
  simp only [htan] at hchk
  generalize hsl : (if side = 0 then st.slope0 else st.slope1) = sl at hchk
  cases hmk : mkPath sbox pts sg (ofQ (un : ℤ) 1000) (ofQ sl 1000) none st.sumClip with
  | none => simp [hmk] at hchk
  | some p =>
  simp only [hmk] at hchk
  cases hmkg : mkPath sbox pts sg (ofQ gu 1000) (ofI 0) (some (ofQ gz 1000)) st.sumClip with
  | none => simp [hmkg] at hchk
  | some gp =>
  simp only [hmkg, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hgu, hgz⟩, hgz1⟩, hchg, hchm⟩ := hchk
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, hBm, hmpos,
    -, hompos, hCpt', hCval, hpts⟩ := sr2CR_tan hz0 hz1 hz2 hτ hR htan
  set xs := (sr2IvRegion st.cuts sg a' b').map fun y i => y i / om i with hxsdef
  have hxs : sr2IvPts pts xs := hpts _ (sr2IvB_region st.cuts sg a' b' hcuts)
  have hxh : sr2IvHull xs x := by
    have h := sr2IvHull_scale hx om
    have e : (fun i => om i * x i / om i) = x := funext fun i => by
      rw [mul_div_cancel_left₀ _ (hompos i).ne']
    rw [e] at h; exact h
  have hRm := hR.R
  have hhm := hR.h
  have hCr0 : 0 < Cr := sr2CR_Cr_pos hCpt hCpos hRm hRpos hhm hhpos _ _
  have hs1m : B.s1.mem (s 1 / s 1) := by
    rw [div_self hs1.ne']
    simp only [mem, hS1.1, hS1.2, one_mul, le_refl, and_self]
  have mkctx : ∀ {step slope : SrIval} {aux : Option SrIval} {q : Path} {u0 lam : ℝ},
      mkPath sbox pts sg step slope aux st.sumClip = some q → step.mem u0 → slope.mem lam →
      Sr2BstCtx q pts s t m e bs Cr u0 lam xs st.sumClip := by
    intro step slope aux q u0 lam hq hu0 hlam
    obtain ⟨hpb, hps, hpst, hpsl, hpaux, -⟩ := sr2IvB_mkPath_basic hq
    exact
      { hmk := by rw [hpb, hps, hpst, hpsl, hpaux]; exact hq
        hu0 := by rw [hpst]; exact hu0
        hlam := by rw [hpsl]; exact hlam
        hB := by rw [hpb]; exact hBm
        hhd := by
          rw [hpb]; show sr2DSmem ⟨sbox.hd0, sbox.hd1, sbox.hd2⟩ _
          rw [e11, e12, e13]; exact ⟨hR.hd0, hR.hd1, hR.hd2⟩
        hpd := by
          rw [hpb]; show sr2DSmem ⟨sbox.pd0, sbox.pd1, sbox.pd2⟩ _
          rw [e14, e15, e16]; exact ⟨hR.pd0, hR.pd1, hR.pd2⟩
        hCpt := by rw [hpb]; exact hCpt'
        hCr := by rw [hpb]; exact hCval
        hCr0 := hCr0.le
        hh := by rw [hpb, e8]; exact hR.h
        hR := by rw [hpb, e9]; exact hR.R
        hL := by rw [hpb, e10]; exact hR.L
        hs := by
          rw [hpb]; show sr2DSmem ⟨sbox.s0, sbox.s1, sbox.s2⟩ _
          rw [e0, e1, e2]; exact ⟨hR.s0, hs1m, hR.s2⟩
        ht := by
          rw [hpb]; show sr2DSmem ⟨sbox.t0, sbox.t1, sbox.t2⟩ _
          rw [e3, e4, e5]; exact ⟨hR.t0, hR.t1, hR.t2⟩
        he := by rw [hpb, e6]; exact hR.eE
        hX := by rw [hpb, e7]; exact hR.X
        hs0 := hs0
        he0 := A.e_pos
        hes := sr2CR_e_lt hz0 hz1 hz2
        hte := fun i => rfl
        hxs := hxs }
  obtain ⟨-, hps, -, -, hpaux, -, -, hlpt, hrpt, hl0, hr0⟩ := sr2IvB_mkPath_basic hmk
  obtain ⟨-, hgps, hgst, -, hgaux, -, -, hglpt, hgrpt, hgl0, hgr0⟩ := sr2IvB_mkPath_basic hmkg
  have hu0 := sr2IvB_mem_ofQ (a := (un : ℤ)) (b := 1000) (by norm_num)
  have hlam := sr2IvB_mem_ofQ (a := sl) (b := 1000) (by norm_num)
  have hU0 := sr2IvB_mem_ofQ (a := gu) (b := 1000) (by norm_num)
  have hZ := sr2IvB_mem_ofQ (a := gz) (b := 1000) (by norm_num)
  have hzero : (ofI 0).mem (0 : ℝ) := by
    have := sr2IvA_mem_ofI 0; push_cast at this; exact this
  have c := mkctx hmk hu0 hlam
  have cg := mkctx hmkg hU0 hzero
  have hU0p : (0 : ℝ) < (gu : ℝ) / ((1000 : ℤ) : ℝ) := by
    have : (0 : ℝ) < gu := by exact_mod_cast hgu
    positivity
  have hZp : (0 : ℝ) < (gz : ℝ) / ((1000 : ℤ) : ℝ) := by
    have : (0 : ℝ) < gz := by exact_mod_cast hgz
    positivity
  have hU0lo : 0 ≤ gp.step.lo := by
    rw [hgst]
    show 0 ≤ srFloorDiv (gu * srTick) 1000
    exact Int.ediv_nonneg (mul_nonneg hgu.le srTick_pos.le) (by norm_num)
  have hglm : gp.left.mem gp.left.loVal := sr2IvB_mem_loVal hglpt
  have hgrm : gp.right.mem gp.right.loVal := sr2IvB_mem_loVal hgrpt
  have hlm : p.left.mem p.left.loVal := sr2IvB_mem_loVal hlpt
  have hrm : p.right.mem p.right.loVal := sr2IvB_mem_loVal hrpt
  have PG := sr2Bst_pathOf cg hxh hgl0 hgr0 fun v hv0 hv1 =>
    sr2Bst_guideInterval cg hgaux hZ hxh t1 gp.left gp.right 0 _ _ hchg hglm hgrm
      (hgl0.trans hgr0) le_rfl le_rfl v hv0 hv1
  have PM := sr2Bst_pathOf c hxh hl0 hr0 fun v hv0 hv1 =>
    sr2Bst_mainInterval c hpaux hgaux (by rw [hgst]; exact hU0) hU0lo hU0p hZ hZp hxh t2 p.left
      p.right 0 _ _ hchm hlm hrm (hl0.trans hr0) le_rfl le_rfl v hv0 hv1
  rw [hgps] at PG
  rw [hps] at PM
  refine ⟨(sg : ℝ), _, _, _, _, ?_, hU0p, hZp, PG, PM⟩
  rw [← hsg]
  rcases hside with rfl | rfl
  · left; norm_num
  · right; norm_num

end Sr2BstReal

section Sr2BstNode

variable {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}
  {st : Settings}

/-- **The radial per-group statement at a node** (the body of CapFinal's `Sr2CFRadialOK`). -/
theorem sr2Bst_radial (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (hcuts : 2 ≤ st.cuts.length)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) (B : Box) (hB : boxAt gs C = some B)
    (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (gu gz : ℤ) (t1 t2 : Trace)
    (hchk : checkGroup st B side a' b' un (.radial gu gz t1 t2) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i)) :
    Sr2CapPathBoostReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
      (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) x (sr2GI_e (C.zpt u))
      (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) (sr2CR_Cr B st.du st.dv) := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact sr2Bst_path_core hz0 hz1 hz2 (sr2GI_tau_pos hok) hR hS.C_pt hS.pos.1 hS.pos.2.2.2.1
    hS.pos.2.2.2.2.1 hS.S_pt st hcuts side a' b' un hside gu gz t1 t2 hchk x hx

end Sr2BstNode

end Modular
end APSPResearch
