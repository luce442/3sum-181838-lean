/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKFast of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKZ
set_option maxHeartbeats 1800000

/-! # CapK (part 2): the fast leaf checker

Transcriptions of `Path.horizontal`, `Path.boosted`, `Path.angles`, `tangentLine`, `corners`,
`dual`, `leafOK` and `checkInterval` (ModSr2CapMove / ModSr2CapCheck) on the pair encoding of
CapK.Z, with bare recursors for every branch. Each `bind` source that is not a single function
call in the reference is a named function here (so the equivalence proof is one `simp` per
function). The group setup (`tangent`, `mkPath`) stays the reference code and is encoded once
per group. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-- the tick `10^14` as a pair -/
abbrev kT : Zp := ⟨100000000000000, 0⟩

structure V3P where
  i0 : IvP
  i1 : IvP
  i2 : IvP

def V3P.dec (v : V3P) : V3 := ⟨v.i0.dec, v.i1.dec, v.i2.dec⟩
def encV3 (v : V3) : V3P := ⟨encI v.i0, encI v.i1, encI v.i2⟩
def V3P.get (v : V3P) : ℕ → IvP
  | 0 => v.i0
  | 1 => v.i1
  | _ => v.i2
noncomputable def V3P.allPos (v : V3P) : Bool :=
  band (band (zpos v.i0.lo) (zpos v.i1.lo)) (zpos v.i2.lo)

structure BoxP where
  C : IvP
  B0 : IvP
  B1 : IvP
  B2 : IvP
  s0 : IvP
  s1 : IvP
  s2 : IvP
  t0 : IvP
  t1 : IvP
  t2 : IvP
  e : IvP
  X : IvP
  h : IvP
  R : IvP
  hd0 : IvP
  hd1 : IvP
  hd2 : IvP
  pd0 : IvP
  pd1 : IvP
  pd2 : IvP
  L : IvP

def BoxP.dec (b : BoxP) : Box :=
  ⟨b.C.dec, b.B0.dec, b.B1.dec, b.B2.dec, b.s0.dec, b.s1.dec, b.s2.dec, b.t0.dec, b.t1.dec,
   b.t2.dec, b.e.dec, b.X.dec, b.h.dec, b.R.dec, b.hd0.dec, b.hd1.dec, b.hd2.dec, b.pd0.dec,
   b.pd1.dec, b.pd2.dec, b.L.dec⟩
def encBox (b : Box) : BoxP :=
  ⟨encI b.C, encI b.B0, encI b.B1, encI b.B2, encI b.s0, encI b.s1, encI b.s2, encI b.t0,
   encI b.t1, encI b.t2, encI b.e, encI b.X, encI b.h, encI b.R, encI b.hd0, encI b.hd1,
   encI b.hd2, encI b.pd0, encI b.pd1, encI b.pd2, encI b.L⟩
def BoxP.hd (b : BoxP) : V3P := ⟨b.hd0, b.hd1, b.hd2⟩
def BoxP.pd (b : BoxP) : V3P := ⟨b.pd0, b.pd1, b.pd2⟩
def BoxP.s (b : BoxP) : V3P := ⟨b.s0, b.s1, b.s2⟩
def BoxP.t (b : BoxP) : V3P := ⟨b.t0, b.t1, b.t2⟩

structure VertP where
  U : IvP
  T : IvP
  A : IvP
  Z : IvP

def VertP.dec (x : VertP) : Vert := ⟨x.U.dec, x.T.dec, x.A.dec, x.Z.dec⟩
def encVert (x : Vert) : VertP := ⟨encI x.U, encI x.T, encI x.A, encI x.Z⟩

structure PathP where
  box : BoxP
  sign : Zp
  step : IvP
  slope : IvP
  H : V3P
  P : V3P
  verts : List VertP
  base : V3P
  left : IvP
  right : IvP
  factor : IvP
  lowerB : IvP
  alpha : IvP
  aux : Option IvP

def PathP.dec (p : PathP) : Path :=
  ⟨p.box.dec, p.sign.dec, p.step.dec, p.slope.dec, p.H.dec, p.P.dec, p.verts.map VertP.dec,
   p.base.dec, p.left.dec, p.right.dec, p.factor.dec, p.lowerB.dec, p.alpha.dec,
   p.aux.map IvP.dec⟩
def encPath (p : Path) : PathP :=
  ⟨encBox p.box, encZ p.sign, encI p.step, encI p.slope, encV3 p.H, encV3 p.P,
   p.verts.map encVert, encV3 p.base, encI p.left, encI p.right, encI p.factor, encI p.lowerB,
   encI p.alpha, p.aux.map encI⟩

def decP (x : IvP × IvP) : SrIval × SrIval := (x.1.dec, x.2.dec)

/-! ## §1. Path functions -/

noncomputable def PathP.rate (p : PathP) (v : IvP) : IvP := iadd p.step (imul v p.slope)

noncomputable def kweightsOf (base hd pd : V3P) (sign : Zp) (slope v : IvP) : V3P :=
  let k := imulInt sign slope
  ⟨iadd base.i0 (imul v (iadd hd.i0 (imul k pd.i0))),
   iadd base.i1 (imul v (iadd hd.i1 (imul k pd.i1))),
   iadd base.i2 (imul v (iadd hd.i2 (imul k pd.i2)))⟩

noncomputable def PathP.weights (p : PathP) (v : IvP) : V3P :=
  kweightsOf p.base p.box.hd p.box.pd p.sign p.slope v

/-- `(l.map F).foldl (max · ·.hi) m` -/
noncomputable def kmaxHi (F : VertP → IvP) (l : List VertP) : Zp → Zp :=
  @List.rec VertP (fun _ => Zp → Zp) (fun m => m) (fun x _ ih m => ih (zmax m (F x).hi)) l

noncomputable def PathP.cost (p : PathP) (v theta : IvP) : IvP :=
  isub (imul p.box.C (ipt (kmaxHi (fun x => iadd (iadd x.A (imul v x.Z)) (imul theta x.T))
    p.verts z0))) (imul (imul theta p.box.h) v)

noncomputable def kloss (p : PathP) (gamma b v : IvP) : Option IvP :=
  idiv (iadd (imul p.box.C (ipt (kmaxHi (fun x => iadd (isub x.U (imul gamma x.T))
      (imul b (iadd x.A (imul v x.Z)))) p.verts z0))) (imul (imul gamma p.box.h) v))
    (p.rate v)

/-- `Path.horizontal` on the two ends `[lo, hi]`. -/
noncomputable def PathP.horizontal (p : PathP) (lo hi gamma : IvP) : Option IvP :=
  @Option.rec IvP (fun _ => Option IvP)
    (let b := iposMaxL [ineg (isub p.P.i0 (imul gamma p.H.i0)), ineg (isub p.P.i1 (imul gamma p.H.i1)),
      ineg (isub p.P.i2 (imul gamma p.H.i2))]
     obind (kloss p gamma b lo) fun L1 => obind (kloss p gamma b hi) fun L2 =>
       some (ilower (imul (isub p.box.R (ipt (zmax (zmax L1.hi L1.hi) L2.hi))) p.box.L)))
    (fun limit => some (ilower (isq limit))) p.aux

noncomputable def PathP.angles (p : PathP) (f : IvP) : Option (IvP × IvP) :=
  bsel (band (zpos f.lo) (zle f.lo kT))
    (let b := ilower (imul p.lowerB (iaddI (idivN f 6) ⟨1, 0⟩))
     obind (isqrt f) fun rf =>
     obind (idiv p.factor b) fun q =>
       some (iminLo (imul rf b)
         [bsel (zlt ⟨13000000000000, 0⟩ p.box.X.lo) (iofQ ⟨210, 0⟩ ⟨1000, 0⟩)
           (iofQ ⟨291, 0⟩ ⟨1000, 0⟩)], iupper q))
    none

/-- `Path.boosted` on the two ends `[lo, hi]` (`g` the guide). -/
noncomputable def PathP.boosted (p g : PathP) (lo hi gamma : IvP) : Option (IvP × IvP) :=
  obind g.aux fun limit =>
  obind (p.horizontal lo hi gamma) fun f =>
  bsel (bor (zle f.lo (isq limit).hi) (zlt kT f.lo)) (some (f, iofN 0))
  (obind (isqrt f) fun rf =>
   let B := imul g.step (iposMaxL [isub (imul gamma p.H.i0) p.P.i0, isub (imul gamma p.H.i1) p.P.i1,
     isub (imul gamma p.H.i2) p.P.i2])
   let r1 := p.rate lo
   let r2 := p.rate hi
   obind (idiv g.step (ipt (zmax (zmax r1.hi r1.hi) r2.hi))) fun q1 =>
   let b := ilower (idivN (iadd B q1) 2)
   bsel (zle kT b.lo) (some (iofN 2, iofN 0))
   (obind (idiv (isub (ilower rf) limit) (isubI ⟨1, 0⟩ b)) fun q2 =>
    let z := ilower (iadd limit q2)
    bsel (zlt kT z.lo) (some (iofN 2, iofN 0))
    (obind (idiv limit z) fun q3 =>
     let ratio := ilower (isubI ⟨1, 0⟩ q3)
     let den0 := isubI ⟨1, 0⟩ (imul (ilower B) ratio)
     bsel (znn (zneg den0.hi)) (some (iofN 2, iofN 0))
     (obind (idiv (imul (imul (imul g.step ratio)
         (ipt (zmin (zmin r1.lo r1.lo) r2.lo))) f)
       (imul p.box.L (bsel (znn (zneg den0.lo)) (iofN 1) den0))) fun credit =>
      some (ilower (isq z), ilower credit)))))

/-! ## §2. Tangent line and corners -/

noncomputable def ktlStep (alpha d U h : IvP) (den : ℕ) : Option IvP :=
  let t := iadd h (idivN (iofN 1) den)
  obind (idiv (imul (iaddI (imul (imulInt ⟨3, 0⟩ alpha) (isq t)) ⟨1, 0⟩) d) U) fun q =>
  some (bsel (znn (zneg (isub (iadd d (imul (imul (imulInt ⟨2, 0⟩ alpha) (isq t)) t)) q).hi)) t h)

noncomputable def ktlLoop (alpha d U : IvP) (l : List ℕ) : IvP → Option IvP :=
  @List.rec ℕ (fun _ => IvP → Option IvP) (fun h => some h)
    (fun i _ ih h => obind (ktlStep alpha d U h i) ih) l

/-- the `h` of `tangentLine` -/
noncomputable def ktlH (c U d gap alpha : IvP) (plus : Bool) : Option IvP :=
  bsel (znn d.lo)
    (obind (idiv (imulInt ⟨3, 0⟩ (isub gap (imul c d))) (isubI ⟨1, 0⟩ c)) fun q =>
      some (ipt (zmax z0 (iminLo (idivN (iadd (imulInt ⟨4, 0⟩ d) q) 7)
        [iofQ ⟨75, 0⟩ ⟨100, 0⟩]).lo)))
    (bsel plus (ktlLoop alpha d U [1, 2, 4, 8, 16, 32, 64, 128] (iofN 0)) (some (iofN 0)))

noncomputable def ktangentLine (c U d gap alpha : IvP) (plus : Bool) : Option (IvP × IvP) :=
  obind (ktlH c U d gap alpha plus) fun h =>
  let a := ilower (iaddI (imul (imulInt ⟨3, 0⟩ alpha) (isq h)) ⟨1, 0⟩)
  obind (idiv d U) fun dU =>
  obind (idiv (iadd d (iupper (imul (imul (imulInt ⟨2, 0⟩ alpha) (isq h)) h))) a) fun q =>
  some (ilower (imul c a),
    bsel (band (zlt d.hi z0) (not plus)) dU (ipt (zmax q.hi dU.hi)))

noncomputable def kcornerF (box : BoxP) (i : ℕ) (x : IvP) : Option IvP :=
  bsel (band (znn x.lo) (zpos (isub (box.s.get i) x).lo))
    (idiv (imul x (isub (imulInt ⟨2, 0⟩ (box.s.get i)) x)) (imul box.e (box.t.get i)))
    none

noncomputable def kcornerAxis (box : BoxP) (i : ℕ) (z : IvP) : Option IvP :=
  bsel (band (znn z.lo) (zpos (isub (isub (box.s.get i) box.e) z).lo))
    (obind (idiv (imul z (isub (isub (box.t.get i) box.e) z)) (imul box.e (box.t.get i))) fun q =>
     obind (idiv q (iaddI q ⟨1, 0⟩)) fun r => some (ilower r))
    none

noncomputable def kcornerEdge (box : BoxP) (i j : ℕ) (Wi x : IvP) : Option IvP :=
  bsel (band (zpos x.lo) (zpos (isub box.e x).lo))
    (obind (iinv (box.t.get i)) fun a =>
     obind (iinv (box.t.get j)) fun b =>
     obind (iinv (isub box.e x)) fun c =>
     obind (idiv x (box.t.get j)) fun q =>
     obind (idiv (isub (imul x (iadd a b)) (imul (imul Wi x) (iadd c a))) (iaddI q ⟨1, 0⟩)) fun r =>
       some (ilower r))
    none

noncomputable def kedgeIter (e C H0 shift : IvP) (n : ℕ) : IvP → Option IvP :=
  @Nat.rec (fun _ => IvP → Option IvP) (fun V => some V)
    (fun _ ih V => obind (idiv H0 (isubI ⟨1, 0⟩ V)) fun q => ih (iadd e (imul C (isub q shift)))) n

/-- the second `t0` of `cornerEdges` -/
noncomputable def kceT0 (e c H0 shift t0 : IvP) (split : Bool) : Option IvP :=
  bsel split
    (obind (idiv (isub (isub e H0) (imul c shift)) (isubI ⟨1, 0⟩ (imul c shift))) fun q3 =>
      some (iminLo t0 [q3]))
    (some t0)

noncomputable def kcornerEdges (box : BoxP) (c U d C D T X p : IvP) : Option IvP :=
  let H0 := ineg X
  let split := zpos d.lo
  let shift := bsel split (ineg d) D
  obind (kcornerEdge box 0 1 (iofN 0) p) fun W1 =>
  bsel (znn X.hi)
    (obind (idiv (imul C (isub (imul D box.e) T)) (isubI ⟨1, 0⟩ (imul C D))) fun z =>
     obind (kcornerAxis box 1 z) fun A => some (iminLo W1 [A]))
    (bsel (band split (not (band (band (zeq C.lo c.lo) (zlt D.hi z0)) (zle kT U.lo)))) none
     (obind (kedgeIter box.e C H0 shift 6 box.e) fun V =>
      let q := isubI ⟨1, 0⟩ V
      obind (idiv (imul C H0) (isq q)) fun r =>
      bsel (not (band (band (zpos (isub q C).lo) (zpos (isubI ⟨1, 0⟩ r).lo))
          (zpos (isub V box.e).lo))) none
      (bsel (not (znn (isub (isub (iadd (isubI ⟨1, 0⟩ box.e) (imul C shift)) C) H0).lo)) none
       (obind (kcornerAxis box 1 (isub V box.e)) fun A1 =>
        let b0 := bsel split H0 p
        obind (idiv C q) fun q1 =>
        obind (idiv (imul b0 (iaddI q1 ⟨1, 0⟩)) (isubI ⟨1, 0⟩ r)) fun q2 =>
        obind (kceT0 box.e c H0 shift (isub V q2) split) fun t0 =>
        bsel (not (band (zpos t0.lo) (zpos (isubI ⟨1, 0⟩ t0).lo))) none
        (obind (kcornerF box 0 b0) fun F0 =>
         obind (kcornerF box 1 t0) fun F1 =>
         obind (idiv (isubI ⟨1, 0⟩ F0) F1) fun q4 =>
         some (iminLo (iminLo W1 [A1]) [isubI ⟨1, 0⟩ q4]))))))

/-- the `(W1, W2)` of `corners` -/
noncomputable def kcW12 (box : BoxP) (c U d : IvP) (plus : Bool) (C D T X W0 W2b : IvP) :
    Option (IvP × IvP) :=
  let BT := isub T (imul D box.e)
  bsel (zpos BT.lo)
    (obind (idiv BT (isubI ⟨1, 0⟩ D)) fun p =>
     bsel plus
       (obind (kcornerEdge box 0 1 W0 p) fun E => some (iminLo (iofN 0) [E], W2b))
       (obind (kcornerEdge box 1 2 (iofN 0) (isub box.e p)) fun E => some (iofN 0, iminLo W2b [E])))
    (obind (idiv (isub (imul D box.e) T) (iaddI D ⟨1, 0⟩)) fun p =>
     bsel (not (zpos p.lo)) none
     (bsel plus
       (obind (idiv (imul C (isub (imul D box.e) T)) (isubI ⟨1, 0⟩ (imul C D))) fun z =>
        obind (kcornerAxis box 1 z) fun W1 =>
        obind (kcornerEdge box 1 2 W1 (isub box.e p)) fun E => some (W1, iminLo W2b [E]))
       (obind (kcornerEdges box c U d C D T X p) fun W1 => some (W1, W2b))))

noncomputable def kcorners (box : BoxP) (c U d : IvP) (plus : Bool) (alpha : IvP) : Option V3P :=
  let sign : Zp := bsel plus ⟨1, 0⟩ ⟨0, 1⟩
  let X := imulInt sign box.X
  obind (ktangentLine c U (imulInt sign d) (isub box.e X) alpha plus) fun CD =>
  let T := iadd X CD.2
  bsel (not (band (band (band (band (band (band (zpos box.e.lo) (zpos CD.1.lo))
      (zpos (isubI ⟨1, 0⟩ CD.1).lo)) (zpos (isubI ⟨1, 0⟩ CD.2).lo)) (zpos (iaddI CD.2 ⟨1, 0⟩).lo))
      (zpos (isub box.e T).lo)) (zpos (iadd box.e T).lo))) none
  (obind (idiv (imul CD.1 (isub box.e T)) (isubI ⟨1, 0⟩ CD.1)) fun za =>
   obind (kcornerAxis box (bsel plus 0 2) za) fun Wa =>
   let W0 := bsel plus Wa (iofN 0)
   obind (kcornerEdge box 0 2 W0 (idivN (iadd box.e (imulInt sign T)) 2)) fun E02 =>
   obind (kcW12 box c U d plus CD.1 CD.2 T X W0 (iminLo (bsel plus (iofN 0) Wa) [E02])) fun W12 =>
   bsel (not (band (band (zlt W0.hi kT) (zlt W12.1.hi kT)) (zlt W12.2.hi kT))) none
   (obind (kcornerF box 0 icutI) fun Fc0 =>
    obind (kcornerF box 2 icutI) fun Fc2 =>
    bsel (not (band (zle kT (imul (isubI ⟨1, 0⟩ W0) Fc0).lo)
        (zle kT (imul (isubI ⟨1, 0⟩ W12.2) Fc2).lo))) none
    (some ⟨W0, W12.1, W12.2⟩)))

/-! ## §3. Planes and the dual check -/

structure RowsP where
  m00 : Zp
  m01 : Zp
  m02 : Zp
  m10 : Zp
  m11 : Zp
  m12 : Zp
  m20 : Zp
  m21 : Zp
  m22 : Zp
  r0 : Zp
  r1 : Zp
  r2 : Zp

def RowsP.dec (M : RowsP) : Rows :=
  ⟨(M.m00.dec, M.m01.dec, M.m02.dec), (M.m10.dec, M.m11.dec, M.m12.dec),
   (M.m20.dec, M.m21.dec, M.m22.dec), M.r0.dec, M.r1.dec, M.r2.dec⟩

def dec4 (x : Zp × Zp × Zp × Zp) : ℤ × ℤ × ℤ × ℤ := (x.1.dec, x.2.1.dec, x.2.2.1.dec, x.2.2.2.dec)

/-- `planeRow`: `(vk, vi, vj, rhs)` -/
noncomputable def kplaneRow (Wk Wi Wj nk ni nj : IvP) : Option (Zp × Zp × Zp × Zp) :=
  obind (idiv (iadd (imul (isub Wi Wk) nj) (imul (isub Wj Wk) ni)) nk) fun q =>
  some (zmax (isub (isubI ⟨2, 0⟩ Wi) Wj).hi q.hi, (isub Wj Wi).hi, (isub Wi Wj).hi,
    (iadd (imul Wi nj) (imul Wj ni)).lo)

noncomputable def kplanes (n W : V3P) : Option RowsP :=
  obind (kplaneRow W.i0 W.i1 W.i2 n.i0 n.i1 n.i2) fun A =>
  obind (kplaneRow W.i1 W.i2 W.i0 n.i1 n.i2 n.i0) fun B =>
  obind (kplaneRow W.i2 W.i0 W.i1 n.i2 n.i0 n.i1) fun C =>
  some ⟨A.1, A.2.1, A.2.2.1, B.2.2.1, B.1, B.2.1, C.2.1, C.2.2.1, C.1, A.2.2.2, B.2.2.2, C.2.2.2⟩

noncomputable def kvalid (y : V3P) (M : RowsP) (cap : IvP) (v0 v1 v2 : Zp) : Bool :=
  band (band (band (band (band (band (znn v0) (znn v1)) (znn v2))
  (zle (zadd (zadd (zmul v0 M.m00) (zmul v1 M.m10)) (zmul v2 M.m20)) (zmulN 1000000000 y.i0.lo)))
  (zle (zadd (zadd (zmul v0 M.m01) (zmul v1 M.m11)) (zmul v2 M.m21)) (zmulN 1000000000 y.i1.lo)))
  (zle (zadd (zadd (zmul v0 M.m02) (zmul v1 M.m12)) (zmul v2 M.m22)) (zmulN 1000000000 y.i2.lo)))
  (zlt (zmulN 1000000000 cap.hi) (zadd (zadd (zmul v0 M.r0) (zmul v1 M.r1)) (zmul v2 M.r2)))

noncomputable def kdual (p : PathP) (credit lo hi : IvP) (W : V3P) (s : Spec) : Bool :=
  let theta := iofQ (encZ s.theta) ⟨1000000000, 0⟩
  let y : V3P := ⟨iadd p.box.B0 (imul theta p.box.hd0), iadd p.box.B1 (imul theta p.box.hd1),
    iadd p.box.B2 (imul theta p.box.hd2)⟩
  band y.allPos
  (let nLo := p.weights lo
   let nHi := p.weights hi
   let cLo := isub (p.cost lo theta) credit
   let cHi := isub (p.cost hi theta) credit
   @Spec.rec (fun _ => Bool)
    (fun _ v0 v1 v2 =>
      band (oall (kplanes nLo W) fun M =>
              kvalid y M cLo (encZ v0) (encZ v1) (encZ v2))
           (oall (kplanes nHi W) fun M =>
              kvalid y M cHi (encZ v0) (encZ v1) (encZ v2)))
    (fun _ u0 u1 u2 w0 w1 w2 =>
      oall (kplanes y W) fun M =>
        band (kvalid nLo M cLo (encZ u0) (encZ u1) (encZ u2))
             (kvalid nHi M cHi (encZ w0) (encZ w1) (encZ w2)))
    s)

/-! ## §4. Leaves and interval traces -/

noncomputable def kleafOK (q : PathP) (credit lo hi f : IvP) (thr : ℤ) (sm sp : Spec) : Bool :=
  oall (q.angles f) fun cr =>
    let d := iofQ (encZ thr) ⟨1000, 0⟩
    band (band (zlt ⟨0, 325⟩ (encZ thr))
      (oall (kcorners q.box cr.1 cr.2 d false q.alpha) fun W =>
        kdual q credit lo hi W sm))
      (oall (kcorners q.box cr.1 cr.2 d true q.alpha) fun W =>
        kdual q credit lo hi W sp)

/-- `(f, credit)` of a leaf. -/
noncomputable def kleafF (q : PathP) (guide : Option PathP) (lo hi gamma : IvP) : Option (IvP × IvP) :=
  @Option.rec PathP (fun _ => Option (IvP × IvP))
    (obind (q.horizontal lo hi gamma) fun f => some (f, iofN 0))
    (fun g => q.boosted g lo hi gamma) guide

/-- `cutPt` on the pair encoding. -/
noncomputable def icutPt (lo hi : IvP) (k : ℕ) : IvP :=
  ipt (zadd lo.hi (zfdivN (zmulN k (zsub hi.lo lo.hi)) 1024))

noncomputable def kcheckInterval (q : PathP) (guide : Option PathP) (t : Trace) :
    IvP → IvP → ℕ → Bool :=
  @Trace.rec (fun _ => IvP → IvP → ℕ → Bool)
    (fun _ _ ihl ihr lo hi depth =>
      band (Nat.ble depth 16)
        (let mid := idivN (iadd lo hi) 2
         band (ihl lo mid (Nat.succ depth)) (ihr mid hi (Nat.succ depth))))
    (fun gamma lo hi depth =>
      band (Nat.ble depth 16)
        (oall (kleafF q guide lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc =>
          zlt kT fc.1.lo))
    (fun gamma thr sm sp lo hi depth =>
      band (Nat.ble depth 16)
        (oall (kleafF q guide lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc =>
          kleafOK q fc.2 lo hi fc.1 thr sm sp))
    (fun k _ _ ihl ihr lo hi depth =>
      band (Nat.ble depth 16)
        (band (band (band (Nat.blt 0 k) (Nat.blt k 1024)) (zle lo.hi hi.lo))
          (band (ihl lo (icutPt lo hi k) (Nat.succ depth))
            (ihr (icutPt lo hi k) hi (Nat.succ depth)))))
    t

/-- `checkInterval` through the fast checker (encode the path once). -/
noncomputable def ciF (p : Path) (guide : Option Path) (lo hi : SrIval) (t : Trace) (d : ℕ) : Bool :=
  kcheckInterval (encPath p) (guide.map encPath) t (encI lo) (encI hi) d

/-- `checkGroup` with the fast interval checker (the group setup is the reference code). -/
noncomputable def checkGroupF (st : Settings) (box : Box) (side a b u : ℕ) (g : GTrace) : Bool :=
  let sign : ℤ := 1 - 2 * (side : ℤ)
  let slope := if side = 0 then st.slope0 else st.slope1
  match tangent box st.du st.dv (region st.cuts sign a b) with
  | none => false
  | some (sbox, pts) =>
    match mkPath sbox pts sign (ofQ u 1000) (ofQ slope 1000) none st.sumClip with
    | none => false
    | some p =>
      match g with
      | .plain t => ciF p none p.left p.right t 0
      | .radial gu gz side main =>
        decide (0 < gu) && decide (0 < gz) && decide (gz < 1000) &&
        match mkPath sbox pts sign (ofQ gu 1000) (ofI 0) (some (ofQ gz 1000)) st.sumClip with
        | none => false
        | some gp => ciF gp none gp.left gp.right side 0 &&
            ciF p (some gp) p.left p.right main 0

noncomputable def GroupRec.okF (st : Settings) (g : GroupRec) : Bool :=
  match parseGT g.it.data with
  | some t => checkGroupF st g.box g.side g.it.a g.it.b g.it.u t
  | none => false

end APSPResearch.Modular.Sr2Cap.CapK
