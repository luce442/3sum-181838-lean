/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKSetup of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKFast
set_option maxHeartbeats 1800000

/-! # CapK (part 4): the fast group setup

`mkPath` / `setAngles` (ModSr2CapMove §2) on the pair encoding of CapK.Z, with bare recursors for
the vertex lists, and `checkGroupK`: `checkGroup` with the fast setup feeding `kcheckInterval`
directly (no `encPath` round trip). `tangent` and `region` stay the reference code (cheap). -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

noncomputable def kdot3 (x p : V3P) : IvP :=
  iadd (iadd (imul x.i0 p.i0) (imul x.i1 p.i1)) (imul x.i2 p.i2)
noncomputable def ksum3 (x : V3P) : IvP := iadd (iadd x.i0 x.i1) x.i2

/-- `Cap.set_angles`. -/
noncomputable def ksetAngles (b : BoxP) : Option (IvP × IvP × IvP) :=
  ksetAngles2 (isub (iminLo b.s0 [b.s2]) icutI)
where
  ksetAngles2 (a : IvP) : Option (IvP × IvP × IvP) :=
    bsel (zlt kT (zmulN 2 a.lo))
      (obind (iinv (imulInt ⟨4, 0⟩ (isq a))) fun q =>
       obind (isqrt (isubI ⟨1, 0⟩ q)) fun r =>
       obind (iinv (ilower r)) fun fi =>
       obind (idiv (imulInt ⟨2, 0⟩ (ilower r)) ipiHi) fun lb =>
       some (iupper fi, ilower lb, ilower (idivN (isq (ilower r)) 6)))
      none

/-- `Cap.set_angles` with `sum_clip` (`setAnglesClip`). -/
noncomputable def ksetAnglesClip (b : BoxP) : Option (IvP × IvP × IvP) :=
  obind (ksetAngles b) fun fla => ksetAnglesClip2 fla.1 (isub (iadd b.s0 b.s2) icutI)
where
  ksetAnglesClip2 (factor a : IvP) : Option (IvP × IvP × IvP) :=
    bsel (zlt kT a.lo)
      (obind (iinv (isq a)) fun q =>
       obind (isqrt (isubI ⟨1, 0⟩ q)) fun r =>
       obind (idiv (imulInt ⟨2, 0⟩ (ilower r)) ipiHi) fun lb =>
       some (factor, ilower lb, ilower (idivN (isq (ilower r)) 6)))
      none

/-- `setAnglesK`. -/
noncomputable def ksetAnglesK (clip : Bool) (b : BoxP) : Option (IvP × IvP × IvP) :=
  bsel clip (ksetAnglesClip b) (ksetAngles b)

/-- one vertex record from its `U = x·P`, `T = x·H` -/
noncomputable def kvert2 (step slope : IvP) (x : V3P) (U T : IvP) : VertP :=
  ⟨U, T, iadd (ksum3 x) (imul step U), iadd T (imul slope U)⟩

noncomputable def kverts (P H : V3P) (step slope : IvP) (l : List V3P) : List VertP :=
  @List.rec V3P (fun _ => List VertP) []
    (fun x _ ih => kvert2 step slope x (kdot3 x P) (kdot3 x H) :: ih) l

/-- the end interval `(lo.lo, hi.hi)` of one vertex -/
noncomputable def kend2 (b : BoxP) (M r : IvP) (x : VertP) (w w0 : IvP) : Option (Zp × Zp) :=
  bsel (band (zpos w.lo) (zpos w0.lo))
    (obind (idiv (imul b.C (isub x.T (imul M x.A))) w) fun lo =>
     obind (idiv (imul b.C (iadd x.T (imul r x.A))) w0) fun hi => some (lo.lo, hi.hi))
    none

noncomputable def kend (b : BoxP) (M r : IvP) (x : VertP) : Option (Zp × Zp) :=
  kend2 b M r x (iadd b.h (imul (imul b.C M) x.Z)) (isub b.h (imul (imul b.C r) x.Z))

/-- `(min over ends of lo, max over ends of hi)`, starting from `(lo, hi)` -/
noncomputable def kends (b : BoxP) (M r : IvP) (l : List VertP) : Zp → Zp → Option (Zp × Zp) :=
  @List.rec VertP (fun _ => Zp → Zp → Option (Zp × Zp)) (fun lo hi => some (lo, hi))
    (fun x _ ih lo hi => obind (kend b M r x) fun e => ih (zmin lo e.1) (zmax hi e.2)) l

noncomputable def kokEnd (b : BoxP) (base : V3P) (sign : Zp) (step slope v : IvP) : Bool :=
  band (kweightsOf base b.hd b.pd sign slope v).allPos (zpos (iadd step (imul v slope)).lo)

noncomputable def kbase (b : BoxP) (ss : IvP) : V3P :=
  ⟨iadd b.B0 (imul ss b.pd0), iadd b.B1 (imul ss b.pd1), iadd b.B2 (imul ss b.pd2)⟩

noncomputable def kmkPath3 (b : BoxP) (sign : Zp) (step slope : IvP) (aux : Option IvP)
    (clip : Bool) (H P : V3P) (verts : List VertP) (base : V3P) (left right : IvP) :
    Option PathP :=
  bsel (band (kokEnd b base sign step slope left) (kokEnd b base sign step slope right))
    (obind (ksetAnglesK clip b) fun fla =>
      some ⟨b, sign, step, slope, H, P, verts, base, left, right, fla.1, fla.2.1, fla.2.2, aux⟩)
    none

noncomputable def kmkPath2 (b : BoxP) (sign : Zp) (step slope : IvP)
    (aux : Option IvP) (clip : Bool) (H P : V3P) (verts : List VertP) : Option PathP :=
  obind (kends b (iposMaxL [H.i0, H.i1, H.i2]) (iposMaxL [ineg H.i0, ineg H.i1, ineg H.i2])
      verts z0 z0) fun lh =>
    kmkPath3 b sign step slope aux clip H P verts (kbase b (imulInt sign step)) (ipt lh.1)
      (ipt lh.2)

/-- `AffinePath.__init__` + `set_angles`. -/
noncomputable def kmkPath (b : BoxP) (pts : List V3P) (sign : Zp) (step slope : IvP)
    (aux : Option IvP) (clip : Bool) : Option PathP :=
  obind (idiv b.hd0 b.B0) fun H0 => obind (idiv b.hd1 b.B1) fun H1 =>
  obind (idiv b.hd2 b.B2) fun H2 =>
  obind (idiv (imulInt sign b.pd0) b.B0) fun P0 => obind (idiv (imulInt sign b.pd1) b.B1) fun P1 =>
  obind (idiv (imulInt sign b.pd2) b.B2) fun P2 =>
  kmkPath2 b sign step slope aux clip ⟨H0, H1, H2⟩ ⟨P0, P1, P2⟩
    (kverts ⟨P0, P1, P2⟩ ⟨H0, H1, H2⟩ step slope pts)

/-- The interval checks of a group, on fast paths. -/
noncomputable def kgroupBody (B : BoxP) (Q : List V3P) (sg : Zp) (u : ℕ) (slope : ℤ)
    (clip : Bool) (g : GTrace) : Bool :=
  @Option.rec PathP (fun _ => Bool) false (fun p =>
    @GTrace.rec (fun _ => Bool)
      (fun t => kcheckInterval p none t p.left p.right 0)
      (fun gu gz side main =>
        band (band (band (zpos (encZ gu)) (zpos (encZ gz))) (zlt (encZ gz) ⟨1000, 0⟩))
          (@Option.rec PathP (fun _ => Bool) false (fun gp =>
              band (kcheckInterval gp none side gp.left gp.right 0)
                (kcheckInterval p (some gp) main p.left p.right 0))
            (kmkPath B Q sg (iofQ (encZ gu) ⟨1000, 0⟩) (iofN 0)
              (some (iofQ (encZ gz) ⟨1000, 0⟩)) clip))) g)
    (kmkPath B Q sg (iofQ (encZ (u : ℤ)) ⟨1000, 0⟩) (iofQ (encZ slope) ⟨1000, 0⟩) none clip)

/-- `checkGroup` with the fast setup. -/
noncomputable def checkGroupK (st : Settings) (box : Box) (side a b u : ℕ) (g : GTrace) : Bool :=
  let sign : ℤ := 1 - 2 * (side : ℤ)
  let slope := if side = 0 then st.slope0 else st.slope1
  match tangent box st.du st.dv (region st.cuts sign a b) with
  | none => false
  | some (sbox, pts) => kgroupBody (encBox sbox) (pts.map encV3) (encZ sign) u slope st.sumClip g

noncomputable def GroupRec.okK (st : Settings) (g : GroupRec) : Bool :=
  match parseGT g.it.data with
  | some t => checkGroupK st g.box g.side g.it.a g.it.b g.it.u t
  | none => false

end APSPResearch.Modular.Sr2Cap.CapK
