/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKSetupEq of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKSetup
import Submission.Egret.ModSr2CapKFastEq
set_option maxHeartbeats 1800000

/-! # CapK (part 4b): the fast group setup computes exactly the reference setup

`mkPath` is first restated (by `rfl`) through reference-side helpers `rverts`/`rendF`/`rtail`/
`rtail2` whose boundaries match the fast helpers; each piece is then one `ksimp`. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-! ## Reference-side restatement of `mkPath` -/

def rverts (P H : V3) (step slope : SrIval) (pts : List V3) : List Vert :=
  pts.map fun x =>
    let U := dot3 x P
    let T := dot3 x H
    ({ U := U, T := T, A := add (sum3 x) (mul step U), Z := add T (mul slope U) } : Vert)

def rendF (box : Box) (M r : SrIval) (x : Vert) : Option (ℤ × ℤ) := do
  let w := add box.h (mul (mul box.C M) x.Z)
  let w0 := sub box.h (mul (mul box.C r) x.Z)
  if !(decide (0 < w.lo) && decide (0 < w0.lo)) then none else
  let lo ← div (mul box.C (sub x.T (mul M x.A))) w
  let hi ← div (mul box.C (add x.T (mul r x.A))) w0
  pure (lo.lo, hi.hi)

def rtail2 (box : Box) (sign : ℤ) (step slope : SrIval) (aux : Option SrIval) (clip : Bool)
    (H P : V3) (verts : List Vert) (base : V3) (low high : ℤ) : Option Path := do
  let left := pt low
  let right := pt high
  let okEnd (v : SrIval) : Bool :=
    (weightsOf base box.hd box.pd sign slope v).allPos && decide (0 < (add step (mul v slope)).lo)
  if !(okEnd left && okEnd right) then none else
  let (factor, lowerB, alpha) ← setAnglesK clip box
  pure ⟨box, sign, step, slope, H, P, verts, base, left, right, factor, lowerB, alpha, aux⟩

def rtail (box : Box) (sign : ℤ) (step slope : SrIval) (aux : Option SrIval) (clip : Bool)
    (H P : V3) (verts : List Vert) : Option Path :=
  let ss := mulInt sign step
  let base : V3 := ⟨add box.B0 (mul ss box.pd0), add box.B1 (mul ss box.pd1),
    add box.B2 (mul ss box.pd2)⟩
  let M := posMaxL [H.i0, H.i1, H.i2]
  let r := posMaxL [neg H.i0, neg H.i1, neg H.i2]
  (verts.mapM (rendF box M r)).bind fun ends =>
    rtail2 box sign step slope aux clip H P verts base (ends.foldl (fun m e => min m e.1) 0)
      (ends.foldl (fun m e => max m e.2) 0)

theorem mkPath_eq (box : Box) (pts : List V3) (sign : ℤ) (step slope : SrIval)
    (aux : Option SrIval) (clip : Bool) :
    mkPath box pts sign step slope aux clip =
      (div box.hd0 box.B0).bind fun H0 => (div box.hd1 box.B1).bind fun H1 =>
      (div box.hd2 box.B2).bind fun H2 =>
      (div (mulInt sign box.pd0) box.B0).bind fun P0 =>
      (div (mulInt sign box.pd1) box.B1).bind fun P1 =>
      (div (mulInt sign box.pd2) box.B2).bind fun P2 =>
      rtail box sign step slope aux clip ⟨H0, H1, H2⟩ ⟨P0, P1, P2⟩
        (rverts ⟨P0, P1, P2⟩ ⟨H0, H1, H2⟩ step slope pts) := rfl

/-! ## Pieces -/

def decZ2 (q : Zp × Zp) : ℤ × ℤ := (q.1.dec, q.2.dec)
def dec3 (x : IvP × IvP × IvP) : SrIval × SrIval × SrIval := (x.1.dec, x.2.1.dec, x.2.2.dec)

theorem some_decZ2 (a b : Zp) : some (a.dec, b.dec) = (some (a, b)).map decZ2 := Eq.trans rfl rfl
theorem some_dec3 (a b c : IvP) : some (a.dec, b.dec, c.dec) = (some (a, b, c)).map dec3 :=
  Eq.trans rfl rfl
theorem r_two (a : Zp) : 2 * a.dec = (zmulN 2 a).dec := by simp
theorem r_piHi : Sr2Cap.piHi = ipiHi.dec := dec_ipiHi.symm
theorem r_Vertmk (a b c d : IvP) : Vert.mk a.dec b.dec c.dec d.dec = (VertP.mk a b c d).dec :=
  Eq.trans rfl rfl
theorem some_decPath (b : BoxP) (s : Zp) (st sl : IvP) (H P : V3P) (vs : List VertP) (base : V3P)
    (l r f lb al : IvP) (aux : Option IvP) :
    some (Path.mk b.dec s.dec st.dec sl.dec H.dec P.dec (vs.map VertP.dec) base.dec l.dec r.dec
      f.dec lb.dec al.dec (aux.map IvP.dec)) =
    (some (PathP.mk b s st sl H P vs base l r f lb al aux)).map PathP.dec := Eq.trans rfl rfl

theorem r_setAngles (b : BoxP) : setAngles b.dec = (ksetAngles b).map dec3 := by
  simp only [setAngles, ksetAngles, ksetAngles.ksetAngles2]
  ksimp [r_two, r_piHi, some_dec3, BoxP.dec_s0, BoxP.dec_s2]

/-- The `sum_clip` tail of `setAnglesClip` (reference side, boundary of `ksetAnglesClip2`). -/
def rclip2 (factor a : SrIval) : Option (SrIval × SrIval × SrIval) :=
  if !(decide (srTick < a.lo)) then none else do
  let q ← inv (sq a)
  let r ← sqrt (Sr2Cap.isub 1 q)
  let j := lower r
  let lowerB := lower (← div (mulInt 2 j) piHi)
  let alpha := lower (divN (sq j) 6)
  pure (factor, lowerB, alpha)

theorem setAnglesClip_eq (box : Box) :
    setAnglesClip box = (setAngles box).bind fun fla =>
      rclip2 fla.1 (sub (add box.s0 box.s2) cutI) := by
  unfold setAnglesClip rclip2
  cases setAngles box with
  | none => rfl
  | some fla => obtain ⟨f, l, a⟩ := fla; rfl

theorem r_clip2 (f a : IvP) : rclip2 f.dec a.dec = (ksetAnglesClip.ksetAnglesClip2 f a).map dec3 := by
  simp only [rclip2, ksetAnglesClip.ksetAnglesClip2]
  ksimp [r_two, r_piHi, some_dec3]

theorem r_setAnglesClip (b : BoxP) : setAnglesClip b.dec = (ksetAnglesClip b).map dec3 := by
  rw [setAnglesClip_eq, r_setAngles]
  unfold ksetAnglesClip
  cases ksetAngles b with
  | none => rfl
  | some fla =>
    obtain ⟨f, l, a⟩ := fla
    rw [Option.map_some, Option.bind_some, obind_eq, Option.bind_some, BoxP.dec_s0, BoxP.dec_s2,
      r_add, r_cutI, r_sub]
    exact r_clip2 f _

theorem setAnglesK_false (b : Box) : setAnglesK false b = setAngles b := by
  simp only [setAnglesK, Bool.false_eq_true, if_false]
theorem setAnglesK_true (b : Box) : setAnglesK true b = setAnglesClip b := by
  simp only [setAnglesK, if_true]
-- (not `rfl`: lazy delta would unfold `ksetAngles` before `bsel` and blow up)
theorem ksetAnglesK_false (b : BoxP) : ksetAnglesK false b = ksetAngles b := by
  rw [ksetAnglesK, bsel_false']
theorem ksetAnglesK_true (b : BoxP) : ksetAnglesK true b = ksetAnglesClip b := by
  rw [ksetAnglesK, bsel_true']

theorem r_setAnglesK (clip : Bool) (b : BoxP) :
    setAnglesK clip b.dec = (ksetAnglesK clip b).map dec3 := by
  cases clip
  · rw [setAnglesK_false, ksetAnglesK_false]; exact r_setAngles b
  · rw [setAnglesK_true, ksetAnglesK_true]; exact r_setAnglesClip b

theorem r_weightsOf (base hd pd : V3P) (sign : Zp) (slope v : IvP) :
    weightsOf base.dec hd.dec pd.dec sign.dec slope.dec v.dec =
      (kweightsOf base hd pd sign slope v).dec := by
  ksimp [weightsOf, kweightsOf, r_V3mk]

theorem kverts_cons (P H : V3P) (step slope : IvP) (x : V3P) (l : List V3P) :
    kverts P H step slope (x :: l) =
      kvert2 step slope x (kdot3 x P) (kdot3 x H) :: kverts P H step slope l := rfl

theorem r_verts (P H : V3P) (step slope : IvP) (l : List V3P) :
    rverts P.dec H.dec step.dec slope.dec (l.map V3P.dec) =
      (kverts P H step slope l).map VertP.dec := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [rverts] at ih ⊢
    rw [List.map_cons, List.map_cons, ih, kverts_cons, List.map_cons]
    congr 1
    ksimp [dot3, sum3, kdot3, ksum3, kvert2, r_Vertmk]

theorem r_rendF (b : BoxP) (M r : IvP) (x : VertP) :
    rendF b.dec M.dec r.dec x.dec = (kend b M r x).map decZ2 := by
  ksimp [rendF, kend, kend2, some_decZ2]

theorem kends_cons (b : BoxP) (M r : IvP) (x : VertP) (l : List VertP) (lo hi : Zp) :
    kends b M r (x :: l) lo hi =
      obind (kend b M r x) fun e => kends b M r l (zmin lo e.1) (zmax hi e.2) := rfl

theorem r_ends {α : Type} (b : BoxP) (M r : IvP) (vs : List VertP) (K : ℤ → ℤ → Option α)
    (lo hi : Zp) :
    ((vs.map VertP.dec).mapM (rendF b.dec M.dec r.dec)).bind (fun ends =>
        K (ends.foldl (fun m e => min m e.1) lo.dec) (ends.foldl (fun m e => max m e.2) hi.dec)) =
      (kends b M r vs lo hi).bind (fun q => K q.1.dec q.2.dec) := by
  induction vs generalizing lo hi with
  | nil => rfl
  | cons x vs ih =>
    rw [List.map_cons, List.mapM_cons, r_rendF, kends_cons, obind_eq]
    cases h : kend b M r x with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.bind_some, decZ2, Option.bind_assoc, pure_some',
        bind_bind', List.foldl_cons]
      rw [r_min, r_max]
      exact ih _ _

theorem r_tail2 (b : BoxP) (sign : Zp) (step slope : IvP) (aux : Option IvP) (clip : Bool)
    (H P : V3P) (vs : List VertP) (base : V3P) (low high : Zp) :
    rtail2 b.dec sign.dec step.dec slope.dec (aux.map IvP.dec) clip H.dec P.dec (vs.map VertP.dec)
        base.dec low.dec high.dec =
      (kmkPath3 b sign step slope aux clip H P vs base (ipt low) (ipt high)).map PathP.dec := by
  simp only [rtail2, kmkPath3, kokEnd, r_setAnglesK]
  ksimp [r_weightsOf, r_allPos, dec3, some_decPath]

theorem r_tail (b : BoxP) (sign : Zp) (step slope : IvP) (aux : Option IvP) (clip : Bool)
    (H P : V3P) (vs : List VertP) :
    rtail b.dec sign.dec step.dec slope.dec (aux.map IvP.dec) clip H.dec P.dec (vs.map VertP.dec) =
      (kmkPath2 b sign step slope aux clip H P vs).map PathP.dec := by
  simp only [rtail, kmkPath2, kbase]
  simp only [r_mulIntD, V3P.dec_i0, V3P.dec_i1, V3P.dec_i2, r_neg, r_posMax3, BoxP.dec_B0,
    BoxP.dec_B1, BoxP.dec_B2, BoxP.dec_pd0, BoxP.dec_pd1, BoxP.dec_pd2, r_mul, r_add, r_V3mk]
  rw [show (0 : ℤ) = z0.dec from rfl, r_ends, obind_eq]
  simp only [r_tail2, bind_map_out]

theorem r_mkPath (b : BoxP) (pts : List V3P) (sign : Zp) (step slope : IvP) (aux : Option IvP)
    (clip : Bool) :
    mkPath b.dec (pts.map V3P.dec) sign.dec step.dec slope.dec (aux.map IvP.dec) clip =
      (kmkPath b pts sign step slope aux clip).map PathP.dec := by
  rw [mkPath_eq]
  simp only [BoxP.dec_hd0, BoxP.dec_hd1, BoxP.dec_hd2, BoxP.dec_pd0, BoxP.dec_pd1, BoxP.dec_pd2,
    BoxP.dec_B0, BoxP.dec_B1, BoxP.dec_B2, r_mulIntD, r_div, bind_map_comp, r_V3mk, r_verts,
    r_tail, kmkPath, obind_eq, bind_map_out]

/-! ## The group check -/

theorem r_mkPathE (box : Box) (pts : List V3) (sign : ℤ) (step slope : IvP) (aux : Option IvP)
    (clip : Bool) :
    mkPath box pts sign step.dec slope.dec (aux.map IvP.dec) clip =
      (kmkPath (encBox box) (pts.map encV3) (encZ sign) step slope aux clip).map PathP.dec := by
  rw [← r_mkPath]
  simp only [dec_encBox, List.map_map, Function.comp_def, dec_encV3, List.map_id', dec_encZ]

theorem r_ofQ1000 (x : ℤ) : ofQ x 1000 = (iofQ (encZ x) ⟨1000, 0⟩).dec := by simp

theorem checkGroupK_eq : checkGroupK = checkGroup := by
  funext st box side a b u g
  simp only [checkGroupK, checkGroup]
  cases h : tangent box st.du st.dv (region st.cuts (1 - 2 * (side : ℤ)) a b) with
  | none => rfl
  | some sp =>
    obtain ⟨sbox, pts⟩ := sp
    simp only []
    unfold kgroupBody
    have e1 := r_mkPathE sbox pts (1 - 2 * (side : ℤ)) (iofQ (encZ (u : ℤ)) ⟨1000, 0⟩)
      (iofQ (encZ (if side = 0 then st.slope0 else st.slope1)) ⟨1000, 0⟩) none st.sumClip
    simp only [Option.map_none, ← r_ofQ1000] at e1
    rw [e1]
    cases hk : kmkPath (encBox sbox) (pts.map encV3) (encZ (1 - 2 * (side : ℤ)))
        (iofQ (encZ (u : ℤ)) ⟨1000, 0⟩)
        (iofQ (encZ (if side = 0 then st.slope0 else st.slope1)) ⟨1000, 0⟩) none st.sumClip with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      cases g with
      | plain t =>
        have c0 := r_checkInterval p none t p.left p.right 0
        simp only [Option.map_none] at c0
        simp only [PathP.dec_left, PathP.dec_right, c0]
      | radial gu gz sd mn =>
        have e2 := r_mkPathE sbox pts (1 - 2 * (side : ℤ)) (iofQ (encZ gu) ⟨1000, 0⟩) (iofN 0)
          (some (iofQ (encZ gz) ⟨1000, 0⟩)) st.sumClip
        simp only [Option.map_some, ← r_ofQ1000, dec_iofN, Nat.cast_zero] at e2
        dsimp only
        rw [e2]
        have hc : (decide (0 < gu) && decide (0 < gz) && decide (gz < 1000)) =
            band (band (zpos (encZ gu)) (zpos (encZ gz))) (zlt (encZ gz) ⟨1000, 0⟩) := by
          simp [band_eq]
        rw [hc, b_and]
        congr 1
        cases hg : kmkPath (encBox sbox) (pts.map encV3) (encZ (1 - 2 * (side : ℤ)))
            (iofQ (encZ gu) ⟨1000, 0⟩) (iofN 0) (some (iofQ (encZ gz) ⟨1000, 0⟩)) st.sumClip with
        | none => rfl
        | some gp =>
          have c1 := r_checkInterval gp none sd gp.left gp.right 0
          have c2 := r_checkInterval p (some gp) mn p.left p.right 0
          simp only [Option.map_none, Option.map_some] at c1 c2
          simp only [Option.map_some, PathP.dec_left, PathP.dec_right, c1, c2, b_and]

/-- **The fast-setup group check is the reference group check.** -/
theorem GroupRec.okK_eq : GroupRec.okK = GroupRec.ok := by
  funext st g
  unfold GroupRec.okK
  rw [checkGroupK_eq]
  rfl

end APSPResearch.Modular.Sr2Cap.CapK
