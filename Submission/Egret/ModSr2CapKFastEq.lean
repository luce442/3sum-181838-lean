/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKFastEq of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKFast
import Submission.Egret.ModSr2CapKZEq
set_option maxHeartbeats 1800000

/-! # CapK (part 2b): the fast leaf checker computes exactly the reference checker

Every reference expression is rewritten by `ksimp` into `dec` of the fast expression
(reverse-oriented commutation lemmas), so each equivalence is one `simp only` per function. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-! ## Structures -/

@[simp] theorem V3P.dec_i0 (v : V3P) : v.dec.i0 = v.i0.dec := Eq.trans rfl rfl
@[simp] theorem V3P.dec_i1 (v : V3P) : v.dec.i1 = v.i1.dec := Eq.trans rfl rfl
@[simp] theorem V3P.dec_i2 (v : V3P) : v.dec.i2 = v.i2.dec := Eq.trans rfl rfl
theorem V3P.dec_get (v : V3P) (i : ℕ) : v.dec.get i = (v.get i).dec := by
  rcases i with _ | _ | i <;> exact Eq.trans rfl rfl
@[simp] theorem dec_encV3 (v : V3) : (encV3 v).dec = v := by cases v; simp [encV3, V3P.dec]

section box
variable (b : BoxP)
@[simp] theorem BoxP.dec_C : b.dec.C = b.C.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_B0 : b.dec.B0 = b.B0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_B1 : b.dec.B1 = b.B1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_B2 : b.dec.B2 = b.B2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s0 : b.dec.s0 = b.s0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s1 : b.dec.s1 = b.s1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s2 : b.dec.s2 = b.s2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_t0 : b.dec.t0 = b.t0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_t1 : b.dec.t1 = b.t1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_t2 : b.dec.t2 = b.t2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_e : b.dec.e = b.e.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_X : b.dec.X = b.X.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_h : b.dec.h = b.h.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_R : b.dec.R = b.R.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd0 : b.dec.hd0 = b.hd0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd1 : b.dec.hd1 = b.hd1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd2 : b.dec.hd2 = b.hd2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd0 : b.dec.pd0 = b.pd0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd1 : b.dec.pd1 = b.pd1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd2 : b.dec.pd2 = b.pd2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_L : b.dec.L = b.L.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd : b.dec.hd = b.hd.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd : b.dec.pd = b.pd.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s_get (i : ℕ) : b.dec.s.get i = (b.s.get i).dec := V3P.dec_get b.s i
@[simp] theorem BoxP.dec_t_get (i : ℕ) : b.dec.t.get i = (b.t.get i).dec := V3P.dec_get b.t i
end box

@[simp] theorem dec_encBox (b : Box) : (encBox b).dec = b := by
  cases b; simp [encBox, BoxP.dec]

@[simp] theorem VertP.dec_U (x : VertP) : x.dec.U = x.U.dec := Eq.trans rfl rfl
@[simp] theorem VertP.dec_T (x : VertP) : x.dec.T = x.T.dec := Eq.trans rfl rfl
@[simp] theorem VertP.dec_A (x : VertP) : x.dec.A = x.A.dec := Eq.trans rfl rfl
@[simp] theorem VertP.dec_Z (x : VertP) : x.dec.Z = x.Z.dec := Eq.trans rfl rfl
@[simp] theorem dec_encVert (x : Vert) : (encVert x).dec = x := by
  cases x; simp [encVert, VertP.dec]

section path
variable (p : PathP)
@[simp] theorem PathP.dec_box : p.dec.box = p.box.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_sign : p.dec.sign = p.sign.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_step : p.dec.step = p.step.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_slope : p.dec.slope = p.slope.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_H : p.dec.H = p.H.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_P : p.dec.P = p.P.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_verts : p.dec.verts = p.verts.map VertP.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_base : p.dec.base = p.base.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_left : p.dec.left = p.left.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_right : p.dec.right = p.right.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_factor : p.dec.factor = p.factor.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_lowerB : p.dec.lowerB = p.lowerB.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_alpha : p.dec.alpha = p.alpha.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_aux : p.dec.aux = p.aux.map IvP.dec := Eq.trans rfl rfl
end path

@[simp] theorem dec_encPath (p : Path) : (encPath p).dec = p := by
  cases p; simp [encPath, PathP.dec, List.map_map, Function.comp_def, Option.map_map]

/-! ## The reverse (reference → fast) rewrite set -/

/-- instance-free `decide (a ≤ b)` -/
def iLE (a b : ℤ) : Bool := decide (a ≤ b)
/-- instance-free `decide (a < b)` -/
def iLT (a b : ℤ) : Bool := decide (a < b)
theorem d_le {a b : ℤ} {inst : Decidable (a ≤ b)} : @decide (a ≤ b) inst = iLE a b := by
  simp only [iLE]; congr
theorem d_lt {a b : ℤ} {inst : Decidable (a < b)} : @decide (a < b) inst = iLT a b := by
  simp only [iLT]; congr
theorem d_nle {m k : ℕ} {inst : Decidable (m ≤ k)} : @decide (m ≤ k) inst = Nat.ble m k := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]

section rev
variable (I J : IvP) (a b : Zp)
theorem r_add : add I.dec J.dec = (iadd I J).dec := (dec_iadd I J).symm
theorem r_sub : sub I.dec J.dec = (isub I J).dec := (dec_isub I J).symm
theorem r_mul : SrIval.mul I.dec J.dec = (imul I J).dec := (dec_imul I J).symm
theorem r_sq : SrIval.sq I.dec = (isq I).dec := (dec_isq I).symm
theorem r_neg : neg I.dec = (ineg I).dec := (dec_ineg I).symm
theorem r_lower : lower I.dec = (ilower I).dec := Eq.trans rfl rfl
theorem r_upper : upper I.dec = (iupper I).dec := Eq.trans rfl rfl
theorem r_pt : pt a.dec = (ipt a).dec := Eq.trans rfl rfl
theorem r_div : SrIval.div I.dec J.dec = (idiv I J).map IvP.dec := (dec_idiv I J).symm
theorem r_sqrt : SrIval.sqrt I.dec = (isqrt I).map IvP.dec := (dec_isqrt I).symm
theorem r_inv : inv I.dec = (iinv I).map IvP.dec := (dec_iinv I).symm
theorem r_mulIntD : mulInt a.dec I.dec = (imulInt a I).dec := (dec_imulInt a I).symm
theorem r_mulInt (n : ℕ) [n.AtLeastTwo] :
    mulInt (no_index (OfNat.ofNat n : ℤ)) I.dec = (imulInt ⟨OfNat.ofNat n, 0⟩ I).dec := by
  rw [dec_imulInt]; congr 1
theorem r_mulIntS (c : Bool) :
    mulInt (bsel c 1 (-1)) I.dec = (imulInt (bsel c ⟨1, 0⟩ ⟨0, 1⟩) I).dec := by
  cases c <;> simp [bsel]
theorem r_addI (n : ℤ) : addI I.dec n = (iaddI I (encZ n)).dec := by simp
theorem r_isubI (n : ℤ) : Sr2Cap.isub n I.dec = (isubI (encZ n) I).dec := by simp
theorem r_divN (n : ℕ) [n.AtLeastTwo] :
    divN I.dec (no_index (OfNat.ofNat n : ℤ)) = (idivN I (OfNat.ofNat n)).dec := by simp
theorem r_divNc (n : ℕ) : divN I.dec (n : ℤ) = (idivN I n).dec := by simp
theorem r_ofQ (x y : ℤ) : ofQ x y = (iofQ (encZ x) (encZ y)).dec := by simp
theorem r_ofI0 : ofI 0 = (iofN 0).dec := by simp
theorem r_ofI1 : ofI 1 = (iofN 1).dec := by simp
theorem r_ofI2 : ofI 2 = (iofN 2).dec := by simp
theorem r_cutI : cutI = icutI.dec := by simp
theorem r_minLo1 : minLo I.dec [J.dec] = (iminLo I [J]).dec := by simp
theorem r_posMax3 (K : IvP) : posMaxL [I.dec, J.dec, K.dec] = (iposMaxL [I, J, K]).dec := by simp
theorem r_max : max a.dec b.dec = (zmax a b).dec := (dec_zmax a b).symm
theorem r_min : min a.dec b.dec = (zmin a b).dec := (dec_zmin a b).symm
theorem r_max0 : max (0 : ℤ) a.dec = (zmax z0 a).dec := by simp
theorem r_zadd : a.dec + b.dec = (zadd a b).dec := (dec_zadd a b).symm
theorem r_zmul : a.dec * b.dec = (zmul a b).dec := (dec_zmul a b).symm
theorem r_unit : unitZ * a.dec = (zmulN 1000000000 a).dec := by simp [unitZ]
theorem r_bselI (c : Bool) : bsel c I.dec J.dec = (bsel c I J).dec := by cases c <;> exact Eq.trans rfl rfl
theorem r_bselZ (c : Bool) : bsel c a.dec b.dec = (bsel c a b).dec := by cases c <;> exact Eq.trans rfl rfl
theorem r_encZ_ofNat (n : ℕ) [n.AtLeastTwo] :
    encZ (no_index (OfNat.ofNat n : ℤ)) = ⟨OfNat.ofNat n, 0⟩ := by
  show encZ (n : ℤ) = ⟨n, 0⟩
  simp only [encZ, Zp.mk.injEq]; constructor <;> omega
theorem r_encZ0 : encZ 0 = ⟨0, 0⟩ := Eq.trans rfl rfl
theorem r_encZ1 : encZ 1 = ⟨1, 0⟩ := Eq.trans rfl rfl
theorem r_encZm1 : encZ (-1) = ⟨0, 1⟩ := Eq.trans rfl rfl
theorem r_encZunit : encZ unitZ = ⟨1000000000, 0⟩ := Eq.trans rfl rfl
theorem r_encZbsel (c : Bool) (x y : ℤ) : encZ (bsel c x y) = bsel c (encZ x) (encZ y) := by
  cases c <;> rfl
-- comparisons (on the instance-free `iLE`/`iLT`, see `kpre`)
theorem c_pos : iLT 0 a.dec = zpos a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_nn : iLE 0 a.dec = znn a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_le : iLE a.dec b.dec = zle a b := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_lt : iLT a.dec b.dec = zlt a b := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_beq : (a.dec == b.dec) = zeq a b := by rw [Bool.eq_iff_iff]; simp
theorem c_np : iLE a.dec 0 = znn (zneg a) := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_neg : iLT a.dec 0 = zlt a z0 := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_tlt : iLT srTick a.dec = zlt kT a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_tle : iLE srTick a.dec = zle kT a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_ltt : iLT a.dec srTick = zlt a kT := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_let : iLE a.dec srTick = zle a kT := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_13 : iLT (13 * srTick / 100) a.dec = zlt ⟨13000000000000, 0⟩ a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_thr (t : ℤ) : iLT thresholdFloor t = zlt ⟨0, 325⟩ (encZ t) := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
end rev

theorem IvP.dec_lo' (I : IvP) : I.dec.lo = I.lo.dec := Eq.trans rfl rfl
theorem IvP.dec_hi' (I : IvP) : I.dec.hi = I.hi.dec := Eq.trans rfl rfl
theorem bsel_true' {α : Sort _} (t e : α) : bsel true t e = t := Eq.trans rfl rfl
theorem bsel_false' {α : Sort _} (t e : α) : bsel false t e = e := Eq.trans rfl rfl
-- Bool / Option structure
theorem b_ite {α : Sort _} (P : Prop) {inst : Decidable P} (t e : α) :
    @ite α P inst t e = bsel (@decide P inst) t e := by
  by_cases h : P <;> simp [h]
theorem b_dtrue (c : Bool) {inst : Decidable (c = true)} : @decide (c = true) inst = c := by
  cases c <;> simp
theorem b_not {α : Sort _} (c : Bool) (t e : α) : bsel (!c) t e = bsel c e t := by cases c <;> exact Eq.trans rfl rfl
theorem b_and (x y : Bool) : (x && y) = band x y := (band_eq x y).symm
theorem b_or (x y : Bool) : (x || y) = bor x y := (bor_eq x y).symm
theorem map_bsel {α β : Type} (f : α → β) (c : Bool) (x y : Option α) :
    (bsel c x y).map f = bsel c (x.map f) (y.map f) := by cases c <;> exact Eq.trans rfl rfl
theorem bind_bsel {α β : Type} (c : Bool) (x y : Option α) (k : α → Option β) :
    (bsel c x y).bind k = bsel c (x.bind k) (y.bind k) := by cases c <;> exact Eq.trans rfl rfl
theorem bind_map_comp {α β γ : Type} (x : Option α) (f : α → β) (g : β → Option γ) :
    (x.map f).bind g = x.bind (fun a => g (f a)) := by cases x <;> exact Eq.trans rfl rfl
theorem map_map' {α β γ : Type} (l : List α) (f : α → β) (g : β → γ) :
    (l.map f).map g = l.map (fun a => g (f a)) := by simp only [List.map_map]; rfl
theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a :=
  Eq.trans rfl rfl
theorem bind_none' {α β : Type} (f : α → Option β) : (none : Option α).bind f = none :=
  Eq.trans rfl rfl
theorem pure_some' {α : Type} (a : α) : (pure a : Option α) = some a := Eq.trans rfl rfl
theorem bind_bind' {α β : Type} (x : Option α) (f : α → Option β) : (x >>= f) = x.bind f :=
  Eq.trans rfl rfl
theorem bind_map_out {α β γ : Type} (x : Option α) (k : α → Option β) (f : β → γ) :
    (x.bind fun a => (k a).map f) = (x.bind k).map f := by cases x <;> rfl
theorem bsel_map2 {α β : Type} (f : α → β) (c : Bool) (x y : Option α) :
    bsel c (x.map f) (y.map f) = (bsel c x y).map f := by cases c <;> exact Eq.trans rfl rfl
theorem bsel_map_nr {α β : Type} (f : α → β) (c : Bool) (x : Option α) :
    bsel c (x.map f) none = (bsel c x none).map f := by cases c <;> exact Eq.trans rfl rfl
theorem bsel_map_nl {α β : Type} (f : α → β) (c : Bool) (y : Option α) :
    bsel c none (y.map f) = (bsel c none y).map f := by cases c <;> exact Eq.trans rfl rfl
theorem some_decI (x : IvP) : some x.dec = (some x).map IvP.dec := Eq.trans rfl rfl
theorem some_decP (x y : IvP) : some (x.dec, y.dec) = (some (x, y)).map decP := Eq.trans rfl rfl
theorem some_decV (x : V3P) : some x.dec = (some x).map V3P.dec := Eq.trans rfl rfl
theorem decP_mk (x y : IvP) : decP (x, y) = (x.dec, y.dec) := Eq.trans rfl rfl
theorem some_dec4 (a b c d : Zp) :
    some (a.dec, b.dec, c.dec, d.dec) = (some (a, b, c, d)).map dec4 := Eq.trans rfl rfl
theorem some_decR (M : RowsP) : some M.dec = (some M).map RowsP.dec := Eq.trans rfl rfl
theorem r_RowsP (a b c d e f g h i r0 r1 r2 : Zp) :
    (⟨(a.dec, b.dec, c.dec), (d.dec, e.dec, f.dec), (g.dec, h.dec, i.dec), r0.dec, r1.dec, r2.dec⟩ : Rows) =
      RowsP.dec ⟨a, b, c, d, e, f, g, h, i, r0, r1, r2⟩ := Eq.trans rfl rfl
theorem r_V3mk (a b c : IvP) : V3.mk a.dec b.dec c.dec = (V3P.mk a b c).dec := Eq.trans rfl rfl
theorem decP_eq (x : IvP × IvP) : decP x = (x.1.dec, x.2.dec) := Eq.trans rfl rfl

macro "ksimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [$ls,*, ↓b_ite, ↓b_dtrue, ↓d_le, ↓d_lt, ↓d_nle]) <;> simp (maxSteps := 10000000) only [$ls,*,
    obind_eq, bind_map_comp, bind_bind',
    pure_some', bind_some', bind_none', bind_map_out, bsel_map2, bsel_map_nr,
    bsel_map_nl, some_decI, some_decP, some_decV, some_dec4, some_decR, r_RowsP, r_V3mk, bind_bsel, Option.bind_assoc, map_map', b_ite, b_dtrue, b_not, b_and, b_or, decP_eq,
    r_add, r_sub, r_mul, r_sq, r_neg, r_lower, r_upper, r_pt, r_div, r_sqrt, r_inv,
    r_mulIntD, r_mulInt, r_mulIntS, r_addI, r_isubI, r_divN, r_divNc, r_ofQ, r_ofI0, r_ofI1, r_ofI2, r_cutI,
    r_minLo1, r_posMax3, r_max, r_min, r_max0, r_zadd, r_zmul, r_unit, r_bselI, r_bselZ,
    r_encZ_ofNat, r_encZ0, r_encZ1, r_encZm1, r_encZunit, r_encZbsel,
    c_pos, c_nn, c_le, c_lt, c_beq, c_np, c_neg, c_tlt, c_tle, c_ltt, c_let, c_13, c_thr,
    IvP.dec_lo', IvP.dec_hi', V3P.dec_i0, V3P.dec_i1, V3P.dec_i2,
    BoxP.dec_C, BoxP.dec_B0, BoxP.dec_B1, BoxP.dec_B2, BoxP.dec_e, BoxP.dec_X, BoxP.dec_h,
    BoxP.dec_R, BoxP.dec_hd0, BoxP.dec_hd1, BoxP.dec_hd2, BoxP.dec_L, BoxP.dec_hd, BoxP.dec_pd,
    BoxP.dec_s_get, BoxP.dec_t_get, VertP.dec_U, VertP.dec_T, VertP.dec_A, VertP.dec_Z,
    PathP.dec_box, PathP.dec_sign, PathP.dec_step, PathP.dec_slope, PathP.dec_H, PathP.dec_P,
    PathP.dec_verts, PathP.dec_base, PathP.dec_factor, PathP.dec_lowerB, PathP.dec_alpha,
    PathP.dec_aux]))

set_option maxHeartbeats 2000000

theorem r_cornerF (b : BoxP) (i : ℕ) (x : IvP) :
    cornerF b.dec i x.dec = (kcornerF b i x).map IvP.dec := by
  ksimp [cornerF, kcornerF]
theorem r_cornerAxis (b : BoxP) (i : ℕ) (z : IvP) :
    cornerAxis b.dec i z.dec = (kcornerAxis b i z).map IvP.dec := by
  ksimp [cornerAxis, kcornerAxis]
theorem r_cornerEdge (b : BoxP) (i j : ℕ) (Wi x : IvP) :
    cornerEdge b.dec i j Wi.dec x.dec = (kcornerEdge b i j Wi x).map IvP.dec := by
  ksimp [cornerEdge, kcornerEdge]

theorem ktlStep_eq (alpha d U h : IvP) (den : ℕ) :
    tlStep alpha.dec d.dec U.dec h.dec (den : ℤ) = (ktlStep alpha d U h den).map IvP.dec := by
  ksimp [tlStep, ktlStep]

theorem ktlLoop_cons (alpha d U : IvP) (i : ℕ) (l : List ℕ) (h : IvP) :
    ktlLoop alpha d U (i :: l) h = obind (ktlStep alpha d U h i) (ktlLoop alpha d U l) := rfl

theorem r_tlLoop (alpha d U : IvP) (l : List ℕ) (h : IvP) :
    tlLoop alpha.dec d.dec U.dec h.dec (l.map (fun k : ℕ => (k : ℤ))) =
      (ktlLoop alpha d U l h).map IvP.dec := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, tlLoop, ktlLoop_cons]
    ksimp [ktlStep_eq, ih]

theorem tl_list : ([1, 2, 4, 8, 16, 32, 64, 128] : List ℤ) =
    ([1, 2, 4, 8, 16, 32, 64, 128] : List ℕ).map (fun k : ℕ => (k : ℤ)) := rfl

theorem r_tangentLine (c U d gap alpha : IvP) (plus : Bool) :
    tangentLine c.dec U.dec d.dec gap.dec alpha.dec plus =
      (ktangentLine c U d gap alpha plus).map decP := by
  simp only [tangentLine, tl_list]
  ksimp [ktangentLine, ktlH, r_tlLoop]

theorem kedgeIter_succ (e C H0 shift : IvP) (n : ℕ) (V : IvP) :
    kedgeIter e C H0 shift (n + 1) V =
      obind (idiv H0 (isubI ⟨1, 0⟩ V)) fun q => kedgeIter e C H0 shift n (iadd e (imul C (isub q shift))) :=
  rfl
theorem r_edgeIter (e C H0 shift : IvP) (n : ℕ) (V : IvP) :
    edgeIter e.dec C.dec H0.dec shift.dec n V.dec = (kedgeIter e C H0 shift n V).map IvP.dec := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    rw [kedgeIter_succ]
    simp only [edgeIter]
    ksimp [ih]

theorem r_cornerEdges (box : BoxP) (c U d C D T X p : IvP) :
    cornerEdges box.dec c.dec U.dec d.dec C.dec D.dec T.dec X.dec p.dec =
      (kcornerEdges box c U d C D T X p).map IvP.dec := by
  ksimp [cornerEdges, kcornerEdges, kceT0, r_cornerEdge, r_cornerAxis, r_cornerF, r_edgeIter]

theorem r_corners (box : BoxP) (c U d : IvP) (plus : Bool) (alpha : IvP) :
    corners box.dec c.dec U.dec d.dec plus alpha.dec = (kcorners box c U d plus alpha).map V3P.dec := by
  ksimp [corners, kcorners, kcW12, r_tangentLine, r_cornerEdges, r_cornerEdge, r_cornerAxis,
    r_cornerF]

theorem r_rate (p : PathP) (v : IvP) : p.dec.rate v.dec = (p.rate v).dec := by
  ksimp [Path.rate, PathP.rate]

theorem r_allPos (v : V3P) : v.dec.allPos = v.allPos := by
  ksimp [V3.allPos, V3P.allPos]

theorem r_weights (p : PathP) (v : IvP) : p.dec.weights v.dec = (p.weights v).dec := by
  ksimp [Path.weights, PathP.weights, weightsOf, kweightsOf, r_V3mk]

theorem kmaxHi_fold (F : VertP → IvP) (l : List VertP) (m : Zp) :
    (l.map fun x => (F x).dec).foldl (fun m I => max m I.hi) m.dec = (kmaxHi F l m).dec := by
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.foldl_cons, IvP.dec_hi, r_max]
    exact ih _

theorem r_kmaxHi (F : VertP → IvP) (l : List VertP) :
    posMaxL (l.map fun x => (F x).dec) = (ipt (kmaxHi F l z0)).dec := by
  rw [posMaxL, show (0 : ℤ) = z0.dec from rfl, kmaxHi_fold]; rfl

theorem r_cost (p : PathP) (v theta : IvP) : p.dec.cost v.dec theta.dec = (p.cost v theta).dec := by
  ksimp [Path.cost, PathP.cost, r_kmaxHi]

theorem r_horizontal (p : PathP) (lo hi gamma : IvP) :
    p.dec.horizontal [lo.dec, hi.dec] gamma.dec = (p.horizontal lo hi gamma).map IvP.dec := by
  rcases h : p.aux with _ | limit
  · simp only [Path.horizontal, PathP.horizontal, PathP.dec_aux, h, Option.map_none]
    ksimp [List.mapM_cons, List.mapM_nil, kloss, r_kmaxHi, r_rate, List.headD_cons,
      List.foldl_cons, List.foldl_nil]
  · simp only [Path.horizontal, PathP.horizontal, PathP.dec_aux, h, Option.map_some]
    ksimp [bsel_true']

theorem r_angles (p : PathP) (f : IvP) : p.dec.angles f.dec = (p.angles f).map decP := by
  ksimp [Path.angles, PathP.angles]

theorem r_boosted (p g : PathP) (lo hi gamma : IvP) :
    p.dec.boosted g.dec [lo.dec, hi.dec] gamma.dec = (p.boosted g lo hi gamma).map decP := by
  ksimp [Path.boosted, PathP.boosted, r_horizontal, r_rate, List.map_cons, List.map_nil,
    List.headD_cons, List.foldl_cons, List.foldl_nil]

theorem dec4_eq (x : Zp × Zp × Zp × Zp) : dec4 x = (x.1.dec, x.2.1.dec, x.2.2.1.dec, x.2.2.2.dec) :=
  Eq.trans rfl rfl
theorem RowsP.dec_mk (a b c d e f g h i r0 r1 r2 : Zp) :
    RowsP.dec ⟨a, b, c, d, e, f, g, h, i, r0, r1, r2⟩ =
      ⟨(a.dec, b.dec, c.dec), (d.dec, e.dec, f.dec), (g.dec, h.dec, i.dec), r0.dec, r1.dec, r2.dec⟩ := rfl

theorem RowsP.dec_m0 (M : RowsP) : M.dec.m0 = (M.m00.dec, M.m01.dec, M.m02.dec) := Eq.trans rfl rfl
theorem RowsP.dec_m1 (M : RowsP) : M.dec.m1 = (M.m10.dec, M.m11.dec, M.m12.dec) := Eq.trans rfl rfl
theorem RowsP.dec_m2 (M : RowsP) : M.dec.m2 = (M.m20.dec, M.m21.dec, M.m22.dec) := Eq.trans rfl rfl
theorem RowsP.dec_r0 (M : RowsP) : M.dec.r0 = M.r0.dec := Eq.trans rfl rfl
theorem RowsP.dec_r1 (M : RowsP) : M.dec.r1 = M.r1.dec := Eq.trans rfl rfl
theorem RowsP.dec_r2 (M : RowsP) : M.dec.r2 = M.r2.dec := Eq.trans rfl rfl
theorem r_planeRow (Wk Wi Wj nk ni nj : IvP) :
    planeRow Wk.dec Wi.dec Wj.dec nk.dec ni.dec nj.dec = (kplaneRow Wk Wi Wj nk ni nj).map dec4 := by
  ksimp [planeRow, kplaneRow, dec4_eq]

theorem r_planes (n W : V3P) : planes n.dec W.dec = (kplanes n W).map RowsP.dec := by
  ksimp [planes, kplanes, r_planeRow, dec4_eq]

theorem r_valid' (y : V3P) (M : RowsP) (cap : IvP) (v0 v1 v2 : Zp) :
    valid y.dec M.dec cap.dec v0.dec v1.dec v2.dec = kvalid y M cap v0 v1 v2 := by
  ksimp [valid, kvalid, RowsP.dec_m0, RowsP.dec_m1, RowsP.dec_m2, RowsP.dec_r0, RowsP.dec_r1,
    RowsP.dec_r2]

theorem r_valid (y : V3P) (M : RowsP) (cap : IvP) (v0 v1 v2 : ℤ) :
    valid y.dec M.dec cap.dec v0 v1 v2 = kvalid y M cap (encZ v0) (encZ v1) (encZ v2) := by
  have := r_valid' y M cap (encZ v0) (encZ v1) (encZ v2)
  simpa only [dec_encZ] using this

theorem r_dual (p : PathP) (credit lo hi : IvP) (W : V3P) (s : Spec) :
    dual p.dec credit.dec lo.dec hi.dec W.dec s = kdual p credit lo hi W s := by
  cases s with
  | direct t v0 v1 v2 =>
    simp only [dual, kdual, Spec.theta]
    ksimp [r_V3mk, r_allPos, r_weights, r_cost, r_planes]
    cases h1 : kplanes (p.weights lo) W <;> cases h2 : kplanes (p.weights hi) W <;>
      simp only [Option.map_some, Option.map_none, oall, r_valid, band_eq]
  | inter t u0 u1 u2 w0 w1 w2 =>
    simp only [dual, kdual, Spec.theta]
    ksimp [r_V3mk, r_allPos, r_weights, r_cost, r_planes]
    cases h1 : kplanes ⟨iadd p.box.B0 (imul (iofQ (encZ t) ⟨1000000000, 0⟩) p.box.hd0),
        iadd p.box.B1 (imul (iofQ (encZ t) ⟨1000000000, 0⟩) p.box.hd1),
        iadd p.box.B2 (imul (iofQ (encZ t) ⟨1000000000, 0⟩) p.box.hd2)⟩ W <;>
      simp only [Option.map_some, Option.map_none, oall, r_valid, band_eq]

theorem r_gam (g : ℤ) : ofQ g unitZ = (iofQ (encZ g) ⟨1000000000, 0⟩).dec := by
  simp [unitZ]

theorem r_leafOK (q : PathP) (credit lo hi f : IvP) (thr : ℤ) (sm sp : Spec) :
    leafOK q.dec credit.dec lo.dec hi.dec f.dec thr sm sp = kleafOK q credit lo hi f thr sm sp := by
  simp only [leafOK, kleafOK, r_angles]
  cases h : q.angles f with
  | none => rfl
  | some cr =>
    obtain ⟨c, r⟩ := cr
    simp only [Option.map_some, decP_eq, oall]
    ksimp [r_corners]
    cases h1 : kcorners q.box c r (iofQ (encZ thr) ⟨1000, 0⟩) false q.alpha <;>
    cases h2 : kcorners q.box c r (iofQ (encZ thr) ⟨1000, 0⟩) true q.alpha <;>
      simp [r_dual, oall, Bool.and_assoc]

theorem kci_split (q : PathP) (g : Option PathP) (l r : Trace) (lo hi : IvP) (d : ℕ) :
    kcheckInterval q g (.split l r) lo hi d = band (Nat.ble d 16)
      (band (kcheckInterval q g l lo (idivN (iadd lo hi) 2) (d + 1))
            (kcheckInterval q g r (idivN (iadd lo hi) 2) hi (d + 1))) := rfl
theorem kci_leaf1 (q : PathP) (g : Option PathP) (gamma : ℤ) (lo hi : IvP) (d : ℕ) :
    kcheckInterval q g (.leaf1 gamma) lo hi d = band (Nat.ble d 16)
      (oall (kleafF q g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc => zlt kT fc.1.lo) := rfl
theorem kci_leaf4 (q : PathP) (g : Option PathP) (gamma thr : ℤ) (sm sp : Spec) (lo hi : IvP)
    (d : ℕ) :
    kcheckInterval q g (.leaf4 gamma thr sm sp) lo hi d = band (Nat.ble d 16)
      (oall (kleafF q g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc =>
        kleafOK q fc.2 lo hi fc.1 thr sm sp) := rfl

theorem kci_cut (q : PathP) (g : Option PathP) (k : ℕ) (l r : Trace) (lo hi : IvP) (d : ℕ) :
    kcheckInterval q g (.cut k l r) lo hi d = band (Nat.ble d 16)
      (band (band (band (Nat.blt 0 k) (Nat.blt k 1024)) (zle lo.hi hi.lo))
        (band (kcheckInterval q g l lo (icutPt lo hi k) (d + 1))
          (kcheckInterval q g r (icutPt lo hi k) hi (d + 1)))) := rfl
theorem r_cutPt (lo hi : IvP) (k : ℕ) : cutPt lo.dec hi.dec k = (icutPt lo hi k).dec := by
  simp only [cutPt, icutPt, dec_ipt, dec_zadd, dec_zfdivN, dec_zmulN, dec_zsub, IvP.dec_lo',
    IvP.dec_hi', Nat.cast_ofNat]
  rw [mul_comm]
theorem d_nlt {m k : ℕ} {inst : Decidable (m < k)} : @decide (m < k) inst = Nat.blt m k := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

theorem r_checkInterval (q : PathP) (guide : Option PathP) (t : Trace) (lo hi : IvP) (depth : ℕ) :
    checkInterval q.dec (guide.map PathP.dec) lo.dec hi.dec t depth =
      kcheckInterval q guide t lo hi depth := by
  induction t generalizing lo hi depth with
  | split l r ihl ihr =>
    rw [kci_split]
    simp only [checkInterval, d_nle, b_and]
    rw [show divN (add lo.dec hi.dec) 2 = (idivN (iadd lo hi) 2).dec by simp, ihl, ihr]
  | cut k l r ihl ihr =>
    rw [kci_cut]
    simp only [checkInterval, d_nle, d_nlt, b_and]
    rw [r_cutPt, ihl, ihr, IvP.dec_hi', IvP.dec_lo', ← zle_eq]
  | leaf1 gamma =>
    rw [kci_leaf1]
    simp only [checkInterval, d_nle, b_and, r_gam]
    cases guide with
    | none =>
      simp only [Option.map_none, kleafF, r_horizontal, obind_eq]
      cases h : q.horizontal lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) <;>
        simp [oall, iLT, srTick] <;> congr 1
    | some g =>
      simp only [Option.map_some, kleafF, r_boosted]
      cases h : q.boosted g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) with
      | none => simp [oall]
      | some fc =>
        obtain ⟨f, c⟩ := fc
        simp [oall, decP_eq, iLT, srTick]
        congr 1
  | leaf4 gamma thr sm sp =>
    rw [kci_leaf4]
    simp only [checkInterval, d_nle, b_and, r_gam]
    cases guide with
    | none =>
      simp only [Option.map_none, kleafF, r_horizontal, obind_eq]
      cases h : q.horizontal lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) with
      | none => simp [oall]
      | some f =>
        simp only [Option.map_some, Option.bind_some, oall, r_ofI0, r_leafOK]
    | some g =>
      simp only [Option.map_some, kleafF, r_boosted]
      cases h : q.boosted g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) with
      | none => simp [oall]
      | some fc => obtain ⟨f, c⟩ := fc; simp only [Option.map_some, decP_eq, oall, r_leafOK]

theorem ciF_eq : ciF = checkInterval := by
  funext p g lo hi t d
  have := r_checkInterval (encPath p) (g.map encPath) t (encI lo) (encI hi) d
  simp only [dec_encPath, dec_encI, Option.map_map, Function.comp_def, Option.map_id'] at this
  exact this.symm

theorem checkGroupF_eq : checkGroupF = checkGroup := by
  funext st box side a b u g
  unfold checkGroupF
  rw [ciF_eq]
  rfl

/-- **The fast group check is the reference group check.** -/
theorem GroupRec.okF_eq : GroupRec.okF = GroupRec.ok := by
  funext st g
  unfold GroupRec.okF
  rw [checkGroupF_eq]
  rfl

end APSPResearch.Modular.Sr2Cap.CapK
