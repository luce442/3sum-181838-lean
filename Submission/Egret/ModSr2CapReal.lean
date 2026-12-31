/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapReal of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapRealLeaf
set_option maxHeartbeats 1800000

/-!
# the cap checker cap composition, item 1: box → real for ordinary groups (ModSr2CapReal)

Reference: `cap.md` §§2–6. At a point `z` (`z_i > 0`, `s, t, e` its upper
sides, `τ = sr2GI_tau τ₀ τ₁ τ₂`), with `μ = sr2CR_mu`, `b_* = sr2CR_bs`, `m = sr2CR_m z τ du dv`,
`ω = sr2CR_om z τ du dv` (ModSr2CapRealBase):

* `sr2CR_path_core` / `sr2CR_path`: a **plain** sector group certified by `checkGroup` at a box
  enclosing `z` gives, for every `x` with `ω·x` in the hull of the group's region, the ordinary
  path certificate `Sr2CapPathOrdReal s t m x e b_* Cr` with `Cr = sr2CR_Cr box du dv`
  (`leaf1` leaves give `f > 1`, `leaf4` leaves the angular/dual data);
* `sr2CR_head`: at a box enclosing `z` whose `tangent` passes, every field of
  `Sr2CapPtMix a z` except the loss directions, for every `Cr ≥ max(0, C_true)`;
* `sr2CR_ptMix`: the head plus a path certificate for every `x ≥ 0` with `ω·x = 1` gives
  `Sr2CapPtMix a z`;
* `sr2CR_boxReal`: `boxAt gs C = some B` gives `BoxSem` and `Sr2GIBoxReal` at `z = C.zpt u`.
-/

/-!
## STATUS (CapReal agent)

**Proved (no sorry/axiom/native_decide):**
* ModSr2CapRealBase: defs `sr2CR_mu/bs/m/om/Cr/Ct`; `sr2CR_beta_m`, `sr2CR_om_eq`, `sr2CR_U_dm`,
  `sr2CR_Ct_le` (`C_true ≤ sr2CR_Cr B` at every box enclosing `z`), `sr2CR_tan` (real content of a
  passing `tangent`), scale lemmas `sr2CR_m_scale/I_scale/b_scale`.
* ModSr2CapRealLeaf: `Sr2CRCtx` (real enclosures of a main path), `sr2CR_hor`, `sr2CR_Tst_le`,
  `sr2CR_ang_scale`, `sr2CR_sign`, `sr2CR_interval` (any ordinary trace, `leaf1` included, gives
  `Sr2BstOrdLeaf` of ModSr2CapBoostDefs on `[left, right]`).
* This file: `sr2CR_path_core`, `sr2CR_path` (node form), `sr2CR_Cr_box`, `sr2CR_ptMix`,
  `sr2CR_ptMix_box` (node form, conclusion `Sr2CapPtMix`).

**Design notes.** `m ≠ μ` in general (`tangent` shifts the first masses by `(du, dv)/1000`); the
point lemma takes `Cr` free (any `Cr ≥ max(0, C_true)`), so different sector groups at different
nodes can share one `Cr` (CapFinal proves monotonicity of the path certificates in `Cr`).
`leaf1` (`f > 1`) is excluded geometrically inside `sr2Bst_point` (CapBoost).

**Remaining for the composition (other agents):** the sector cover and tree walk, monotonicity in
`Cr` (CapFinal); radial groups and `sr2Bst_point` (CapBoost).

**Pitfalls.**
* `m ≠ μ`: the tangent shift (`du, dv ≠ 0`) moves the first masses; `ω = (B−δ)/(B+δ)`.
* After `simp only [checkInterval, Bool.and_eq_true] at h`, the shape is `decide _ ∧ A ∧ B`:
  take projections (`h.2.1`), since `obtain ⟨-, …⟩` tries to case on the `decide` equation.
* `Sr2CRCtx` is stated on `p.box`; rewrite `mkPath box …` to `mkPath p.box …` with
  `sr2IvB_mkPath_basic`.
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2CRMain

/-- `boxAt` at a cone gives `BoxSem` and the real box at `z = C.zpt u`. -/
theorem sr2CR_boxReal {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}
    (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B) :
    BoxSem gs C u B ∧
      Sr2GIBoxReal B (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
        (sr2GI_tau τ0 τ1 τ2) a := by
  have hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [Cone3.zpt, Ck.zr, hc.1, hc.2.1, hc.2.2] at hz0
  have hS := boxAt_sound gs C B (groupsWF_ok gs hwf) hB u hu hu0
  exact ⟨hS, sr2GI_box hwf hgs C u hz0 hz1 hz2 hS a hax (sr2GI_tau_pos hok)
    (sr2GI_g_pos hok hax)⟩

/-- `e < s_i` at every positive point. -/
theorem sr2CR_e_lt {z : ℕ → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (i : Fin 3) :
    sr2GI_e z < sr2GI_s z i := by
  have h := sr_simplex_facts (z 0) (z 1) (z 2) hz0 hz1 hz2
  have h0 := (h.2 0).2.1; have h1 := (h.2 1).2.1; have h2 := (h.2 2).2.1
  have e : sr2GI_e z = sr2GI_s z 0 + sr2GI_s z 1 + sr2GI_s z 2 - 2 := rfl
  change sr2GI_s z 0 < 1 at h0; change sr2GI_s z 1 < 1 at h1; change sr2GI_s z 2 < 1 at h2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- `0 < Cr` (the tangent's `C`) at a box with positive `C, R, h`. -/
theorem sr2CR_Cr_pos {B : Box} (hCpt : B.C.lo = B.C.hi) (hC : 0 < B.C.lo) {R hh : ℝ}
    (hR : B.R.mem R) (hR0 : 0 < B.R.lo) (hhh : B.h.mem hh) (hh0 : 0 < B.h.lo) (du dv : ℤ) :
    0 < sr2CR_Cr B du dv := by
  have h1 := sr2CR_Cr_ge B du dv hCpt _ R hh le_rfl hR hhh
  have h2 : 0 < B.C.loVal := div_pos (by exact_mod_cast hC) srTick_real_pos
  have h3 := sr2GI_mem_pos hR hR0
  have h4 := sr2GI_mem_pos hhh hh0
  have h5 : 0 ≤ ((du : ℝ) / 1000) ^ 2 * R := by positivity
  have h6 : 0 ≤ ((dv : ℝ) / 1000) ^ 2 * hh := by positivity
  linarith

/-- **A plain sector group gives ordinary path certificates** (abstract point `z`, real box). -/
theorem sr2CR_path_core {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a)
    (hCpt : B.C.lo = B.C.hi) (hCpos : 0 < B.C.lo) (hhpos : 0 < B.h.lo) (hRpos : 0 < B.R.lo)
    (hS1 : B.s1.lo = srTick ∧ B.s1.hi = srTick)
    (st : Settings) (hcuts : 2 ≤ st.cuts.length) (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (tr : Trace) (hchk : checkGroup st B side a' b' un (.plain tr) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om z τ st.du st.dv i * x i)) :
    Sr2CapPathOrdReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z τ st.du st.dv) x (sr2GI_e z)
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
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, hBm, hmpos,
    -, hompos, hCpt', hCval, hpts⟩ := sr2CR_tan hz0 hz1 hz2 hτ hR htan
  obtain ⟨hpb, hps, hpst, hpsl, hpaux, -, -, hlpt, hrpt, hl0, hr0⟩ := sr2IvB_mkPath_basic hmk
  set xs := (sr2IvRegion st.cuts sg a' b').map fun y i => y i / om i with hxsdef
  have hxs : sr2IvPts pts xs := hpts _ (sr2IvB_region st.cuts sg a' b' hcuts)
  have hxh : sr2IvHull xs x := by
    have h := sr2IvHull_scale hx om
    have e : (fun i => om i * x i / om i) = x := funext fun i => by
      rw [mul_div_cancel_left₀ _ (hompos i).ne']
    rw [e] at h; exact h
  have hu0 := sr2IvB_mem_ofQ (a := (un : ℤ)) (b := 1000) (by norm_num)
  have hlam := sr2IvB_mem_ofQ (a := sl) (b := 1000) (by norm_num)
  have hRm := hR.R
  have hhm := hR.h
  have hCr0 : 0 < Cr := sr2CR_Cr_pos hCpt hCpos hRm hRpos hhm hhpos _ _
  have hs1m : B.s1.mem (s 1 / s 1) := by
    rw [div_self hs1.ne']
    simp only [mem, hS1.1, hS1.2, one_mul, le_refl, and_self]
  have c : Sr2CRCtx p pts s t m e bs Cr ((un : ℤ) / (1000 : ℤ) : ℝ) ((sl : ℝ) / (1000 : ℤ))
      xs st.sumClip := by
    refine
      { hmk := by rw [hpb, hps, hpst, hpsl]; exact hmk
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
  have hH := c.H
  have hP := c.P
  have hlm : p.left.mem p.left.loVal := sr2IvB_mem_loVal hlpt
  have hrm : p.right.mem p.right.loVal := sr2IvB_mem_loVal hrpt
  obtain ⟨hM0, hMi, hvm⟩ := sr2IvB_mkPath_vminus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs hxs
  obtain ⟨hr0', hri, hvp⟩ := sr2IvB_mkPath_vplus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs hxs
  refine ⟨(p.sign : ℝ), _, _, ?_, p.left.loVal, p.right.loVal, _, _, hl0, hr0, hM0, hr0', hMi, hri,
    hvm x hxh, hvp x hxh, fun v hv => ?_⟩
  · rw [hps, ← hsg]
    rcases hside with rfl | rfl
    · left; norm_num
    · right; norm_num
  · obtain ⟨hu, hN⟩ := c.pos v hv.1 hv.2
    exact ⟨hu, hN, sr2CR_interval c hxh tr p.left p.right 0 _ _ hchk hlm hrm (hl0.trans hr0)
      le_rfl le_rfl v hv.1 hv.2⟩

/-- `priceJ/δ = J` at the contact-era sides. -/
theorem sr2CR_J_eq (a : IncAxes) {z : ℕ → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) :
    priceJ (z 0) (z 1) (z 2) a / fDelta (z 0) (z 1) (z 2) = sr2GI_J a (sr2GI_s z) := by
  have hΔ := zb_fDelta_pos (z 0) (z 1) (z 2) hz0 hz1 hz2
  simp only [sr2GI_J, sr2GI_s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  unfold priceJ; simp only [fs]; field_simp

/-- **Assembly of the mixed point certificate** at a box enclosing `z` whose `tangent` passes:
any `Cr ≥ max(0, C_true)` and a path certificate for every loss direction give
`Sr2CapPtMix a z`. -/
theorem sr2CR_ptMix {ax : Axes} {τ0 τ1 τ2 : ℤ} (hok : formsOK ax τ0 τ1 τ2 = true) {a : IncAxes}
    (hax : Sr2GIAxes ax a) {z : ℕ → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    {B : Box} (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_tau τ0 τ1 τ2) a)
    (hhpos : 0 < B.h.lo) {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (htan : tangent B du dv pts = some (box', pts')) {Cr : ℝ}
    (hCt : sr2CR_Ct a z (sr2GI_tau τ0 τ1 τ2) du dv ≤ Cr) (hCr0 : 0 ≤ Cr)
    (hpath : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, sr2CR_om z (sr2GI_tau τ0 τ1 τ2) du dv i * x i = 1 →
      Sr2CapPathOrdReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e z) (sr2CR_bs z (sr2GI_tau τ0 τ1 τ2)) Cr ∨
        Sr2CapPathBoostReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e z) (sr2CR_bs z (sr2GI_tau τ0 τ1 τ2)) Cr) :
    Sr2CapPtMix a (z 0) (z 1) (z 2) := by
  set τ := sr2GI_tau τ0 τ1 τ2 with hτdef
  have hτ : ∀ k, 0 < τ k := sr2GI_tau_pos hok
  have A := sr2GI_at z hz0 hz1 hz2
  have ht0 : ∀ k, 0 < sr2GI_t z k := A.t_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmβ, hm2, -, -, -, -⟩ :=
    sr2CR_tan hz0 hz1 hz2 hτ hR htan
  have hΔ := zb_fDelta_pos (z 0) (z 1) (z 2) hz0 hz1 hz2
  have hJ : 0 ≤ sr2GI_J a (sr2GI_s z) := sr2GI_J_nonneg hok hax z hz0 hz1 hz2
  have hJeq := sr2CR_J_eq a hz0 hz1 hz2
  have hpriceJ : 0 ≤ priceJ (z 0) (z 1) (z 2) a := by
    have : priceJ (z 0) (z 1) (z 2) a = sr2GI_J a (sr2GI_s z) * fDelta (z 0) (z 1) (z 2) := by
      rw [← hJeq]; field_simp
    rw [this]; positivity
  have hbs := sr2CR_bs_pos hz0 hz1 hz2 hτ
  have hG : 0 < sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 := by
    have := A.e_pos; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  have hQ : sr2GI_Q a (sr2CR_mu z τ) = (a.t : ℝ) ^ 2 / sr2CR_mu z τ 0 +
      (a.q : ℝ) ^ 2 / sr2CR_mu z τ 1 + (a.p : ℝ) ^ 2 / sr2CR_mu z τ 2 := by
    simp [sr2GI_Q, sr2GI_g]
  have hC : srV (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2CR_mu z τ) -
      (priceJ (z 0) (z 1) (z 2) a / fDelta (z 0) (z 1) (z 2)) ^ 2 /
        ((a.t : ℝ) ^ 2 / sr2CR_mu z τ 0 + (a.q : ℝ) ^ 2 / sr2CR_mu z τ 1 +
          (a.p : ℝ) ^ 2 / sr2CR_mu z τ 2) +
      srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)
        (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i) ≤
      Cr * (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2) * sr2CR_bs z τ ^ 2 := by
    rw [hJeq, ← hQ]
    have h := hCt
    unfold sr2CR_Ct at h
    rw [div_le_iff₀ (by positivity)] at h
    have e1 : sr2GI_Q a (sr2GI_mu (sr2GI_t z) τ) = sr2GI_Q a (sr2CR_mu z τ) := rfl
    rw [e1] at h
    have e2 : Cr * (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2) =
        Cr * (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2) * sr2CR_bs z τ ^ 2 := by ring
    linarith
  have hh : 0 < sr2CS2_h (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) := sr2GI_mem_pos hR.h hhpos
  exact ⟨hpriceJ, sr2CR_mu z τ, sr2CR_m z τ du dv, sr2CR_bs z τ, Cr, sr2CR_mu_pos hz0 hz1 hz2 hτ,
    sr2CR_mu_sum hz0 hz1 hz2 hτ, sr2CS2_pos_of_beta _ _ ht0 hmβ, sr2CR_m_sum hz0 hz1 hz2 hτ du dv,
    hmβ, hbs, hCr0, hh, hm2, hC, hpath⟩

end Sr2CRMain

/-! ## Node-level forms (`boxAt` at a cone, `z = C.zpt u`) -/

section Node

variable {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}

/-- **A plain sector group at a node** gives ordinary path certificates at `z = C.zpt u`. -/
theorem sr2CR_path (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B)
    (st : Settings) (hcuts : 2 ≤ st.cuts.length) (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (tr : Trace) (hchk : checkGroup st B side a' b' un (.plain tr) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i)) :
    Sr2CapPathOrdReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
      (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) x (sr2GI_e (C.zpt u))
      (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) (sr2CR_Cr B st.du st.dv) := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact sr2CR_path_core hz0 hz1 hz2 (sr2GI_tau_pos hok) hR hS.C_pt hS.pos.1 hS.pos.2.2.2.1
    hS.pos.2.2.2.2.1 hS.S_pt st hcuts side a' b' un hside tr hchk x hx

/-- At a node: `C_true ≤ Cr = sr2CR_Cr B du dv` and `0 < Cr`. -/
theorem sr2CR_Cr_box (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B) (du dv : ℤ) :
    sr2CR_Ct a (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv ≤ sr2CR_Cr B du dv ∧
      0 < sr2CR_Cr B du dv := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact ⟨sr2CR_Ct_le hz0 hz1 hz2 (sr2GI_tau_pos hok) hR hS.C_pt du dv,
    sr2CR_Cr_pos hS.C_pt hS.pos.1 hR.R hS.pos.2.2.2.2.1 hR.h hS.pos.2.2.2.1 du dv⟩

/-- **The mixed point certificate at a node** whose box passes `tangent` (for any `pts`). -/
theorem sr2CR_ptMix_box (hwf : groupsWF gs = true)
    (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B) {du dv : ℤ} {pts : List V3}
    {box' : Box} {pts' : List V3} (htan : tangent B du dv pts = some (box', pts')) {Cr : ℝ}
    (hCt : sr2CR_Ct a (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv ≤ Cr) (hCr0 : 0 ≤ Cr)
    (hpath : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv i * x i = 1 →
      Sr2CapPathOrdReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
          (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e (C.zpt u)) (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) Cr ∨
        Sr2CapPathBoostReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
          (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e (C.zpt u)) (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) Cr) :
    Sr2CapPtMix a (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact sr2CR_ptMix hok hax hz0 hz1 hz2 hR hS.pos.2.2.2.1 htan hCt hCr0 hpath

end Node

end Modular
end APSPResearch
