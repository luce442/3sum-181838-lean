/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapMove of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapForms
set_option maxHeartbeats 1800000

/-!
# the cap checker (part 2): displacement, angular tests, corners and the dual rows (ModSr2CapMove)

Computable port of `brief.py` §§5–6 (lines ~803–1117) for the only
configuration used by the certificates: `edges = True`, radial (class `OnEdges`, a `Radial`
subclass) for the main path and `Auxiliary` for the guide path, with or without `sum_clip`
(`setAnglesK`, `mkPath … clip`). The non-`edges` short-axis lift is intentionally **not** ported;
the checker fails (`none`) rather than silently accepting.

Every operation mirrors brief.py with identical rounding and association (see ModSr2CapForms).

## What each piece certifies (for the cap checker; notation of cap.md)

* `tangent box δ pts` (cap.md §3, first masses `m = μ + b_*(aP_* + b_1H_*)` with
  `(a, b_1) = δ/1000`): new `B_i ⊇ B_i + aP_{*,i} + b_1H_{*,i}` (all `> 0`), new
  `C ⊇ C + a²R + b_1²h` (upper end), and each region vertex `x` is replaced by `x_i/w_i` where
  `w_i ⊇ (B_i − d_i)/(B_i + d_i)` (`> 0`).
* `mkPath` (AffinePath): `H_i ⊇ hd_i/B_i`, `P_i ⊇ ε·pd_i/B_i`, per vertex `U = P·x`, `T = H·x`,
  `A = Σx + u_0 U`, `Z_* = T + λU` (`drift`); `v_- = left ≤ 0 ≤ right = v_+` are the extrema of
  `C(T − MA)/(h + CMZ_*)` and `C(T + rA)/(h − CrZ_*)` with zero (all denominators `> 0`), and
  at both ends `u(v) = u_0 + λv > 0` and all `N_i(v) = base_i + v(hd_i + ελ pd_i) > 0`.
* `Path.horizontal ends γ` (main): lower end of `(R − max_{v∈ends} loss(v))·L`, i.e. a lower
  bound for `f` of (4) on the subinterval `[ends]`, where `loss(v) = (C·[U−γT+b_2(A+vZ_*)]_+ +
  γhv)/u(v)` maximized over vertices with zero, and `b_2 = max(0, max_i(γH_i − P_i))`.
  For the guide (`Auxiliary`) it is `limit²` (conditional on `z ≥ limit`, radial.md).
* `Path.boosted` (radial.md (11)): either `(f, 0)` or `(z², credit)` with the credit subtracted
  from the cost `T_*`.
* `Path.angles f` (cap.md §4 (5)): `c ≤ √f·b` (also capped at `.210`/`.291`), `ratio ≥ 1/(bI)`
  with `b = (2I_+/π)(1+f/6)`, `α = I_+²/6`, `I = √(1 − 1/(4m_*²))`, `m_* = min(s0,s2) − .724`.
* `corners` (cap.md §5 + edges.md): admissible coefficients `W_0, W_1, W_2 < 1` such that (7)
  `Σ (1−W_i)F_i(x_i) ≥ 1` holds at every vertex of the lower polyhedron, for the plane (6) built
  from `(C, D) = tangentLine …` with the given sign.
* `planes n W` (cap.md §6 (8)): integer upper bounds `mat` (ticks) for `M(n)` and lower bounds
  `rhs` for `b(n)`; `valid` checks `uᵀM ≤ bᵀ` (`· UNIT`) and `uᵀ rhs > T_*` with integer
  multipliers `u` (units `10^-9`).
* `dual` (cap.md §6): one of the two contradictions `(a,b) = (N, w)` (direct, constant `u`) or
  `(w, N)` (interchanged, endpoint multipliers), at both ends of the subinterval, with tilt
  `θ = theta/10^9` and `w = B + θ·hd > 0`.
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open SrIval

/-- Python `UNIT`. -/
def unitZ : ℤ := 1000000000

/-- Three intervals (a Python list of length 3). -/
structure V3 where
  i0 : SrIval
  i1 : SrIval
  i2 : SrIval
  deriving Repr, DecidableEq

def V3.get (v : V3) : ℕ → SrIval
  | 0 => v.i0
  | 1 => v.i1
  | _ => v.i2

def V3.allPos (v : V3) : Bool := decide (0 < v.i0.lo) && decide (0 < v.i1.lo) && decide (0 < v.i2.lo)

/-- Python `dot(x, p)` (starting from the integer `0`). -/
def dot3 (x p : V3) : SrIval := add (add (mul x.i0 p.i0) (mul x.i1 p.i1)) (mul x.i2 p.i2)

/-- Python `sum(x, IZERO)`. -/
def sum3 (x : V3) : SrIval := add (add x.i0 x.i1) x.i2

def inv (y : SrIval) : Option SrIval := div (ofI 1) y

def Box.B (b : Box) : V3 := ⟨b.B0, b.B1, b.B2⟩
def Box.hd (b : Box) : V3 := ⟨b.hd0, b.hd1, b.hd2⟩
def Box.pd (b : Box) : V3 := ⟨b.pd0, b.pd1, b.pd2⟩
def Box.s (b : Box) : V3 := ⟨b.s0, b.s1, b.s2⟩
def Box.t (b : Box) : V3 := ⟨b.t0, b.t1, b.t2⟩

/-! ## §1. `tangent` -/

/-- Python `tangent(box, delta, points)` with `delta = [du, dv]` (thousandths). -/
def tangent (box : Box) (du dv : ℤ) (pts : List V3) : Option (Box × List V3) := do
  let u := ofQ du 1000
  let v := ofQ dv 1000
  let d0 := add (mul u box.pd0) (mul v box.hd0)
  let d1 := add (mul u box.pd1) (mul v box.hd1)
  let d2 := add (mul u box.pd2) (mul v box.hd2)
  let B0 := add box.B0 d0
  let B1 := add box.B1 d1
  let B2 := add box.B2 d2
  let w0 ← div (sub box.B0 d0) B0
  let w1 ← div (sub box.B1 d1) B1
  let w2 ← div (sub box.B2 d2) B2
  if !(decide (0 < B0.lo) && decide (0 < B1.lo) && decide (0 < B2.lo) &&
       decide (0 < w0.lo) && decide (0 < w1.lo) && decide (0 < w2.lo)) then none else
  let cap := upper (add (add box.C (mul (sq u) box.R)) (mul (sq v) box.h))
  let pts' ← pts.mapM (fun x => do
    let a ← div x.i0 w0
    let b ← div x.i1 w1
    let c ← div x.i2 w2
    pure (⟨a, b, c⟩ : V3))
  pure ({ box with B0 := B0, B1 := B1, B2 := B2, C := cap }, pts')

/-! ## §2. Affine paths (`AffinePath`, `Cap`, `Radial`, `Auxiliary`) -/

/-- Per-vertex data of an affine path. -/
structure Vert where
  U : SrIval
  T : SrIval
  A : SrIval
  Z : SrIval
  deriving Repr

/-- An `AffinePath` (with the `Cap.set_angles` constants). `aux = some limit` marks an
`Auxiliary` guide path. -/
structure Path where
  box : Box
  sign : ℤ
  step : SrIval
  slope : SrIval
  H : V3
  P : V3
  verts : List Vert
  base : V3
  left : SrIval
  right : SrIval
  factor : SrIval
  lowerB : SrIval
  alpha : SrIval
  aux : Option SrIval
  deriving Repr

/-- Python `AffinePath.rate(v) = step + v·slope`. -/
def Path.rate (p : Path) (v : SrIval) : SrIval := add p.step (mul v p.slope)

/-- Python `AffinePath.weights(v)` (the scaled masses `N(v)`). -/
def weightsOf (base hd pd : V3) (sign : ℤ) (slope v : SrIval) : V3 :=
  let k := mulInt sign slope
  ⟨add base.i0 (mul v (add hd.i0 (mul k pd.i0))),
   add base.i1 (mul v (add hd.i1 (mul k pd.i1))),
   add base.i2 (mul v (add hd.i2 (mul k pd.i2)))⟩

def Path.weights (p : Path) (v : SrIval) : V3 := weightsOf p.base p.box.hd p.box.pd p.sign p.slope v

/-- Python `AffinePath.cost(v, theta)` (without the radial credit). -/
def Path.cost (p : Path) (v theta : SrIval) : SrIval :=
  let support := posMaxL (p.verts.map fun x => add (add x.A (mul v x.Z)) (mul theta x.T))
  sub (mul p.box.C support) (mul (mul theta p.box.h) v)

/-- `Cap.set_angles` (no `sum_clip`): returns `(factor, lower, alpha)`. -/
def setAngles (box : Box) : Option (SrIval × SrIval × SrIval) := do
  let a := sub (minLo box.s0 [box.s2]) cutI
  if !(decide (srTick < 2 * a.lo)) then none else
  let q ← inv (mulInt 4 (sq a))
  let r ← sqrt (isub 1 q)
  let j := lower r
  let factor := upper (← inv j)
  let lowerB := lower (← div (mulInt 2 j) piHi)
  let alpha := lower (divN (sq j) 6)
  pure (factor, lowerB, alpha)

/-- `Cap.set_angles` with `sum_clip` (cap.md §4, the long-side sum): `factor` as in
`setAngles`; `lower` and `alpha` from `I₊ = √(1 − 1/span²)`, `span = s₀ + s₂ − .724 > 1`. -/
def setAnglesClip (box : Box) : Option (SrIval × SrIval × SrIval) := do
  let (factor, _, _) ← setAngles box
  let span := sub (add box.s0 box.s2) cutI
  if !(decide (srTick < span.lo)) then none else
  let q ← inv (sq span)
  let r ← sqrt (isub 1 q)
  let j := lower r
  let lowerB := lower (← div (mulInt 2 j) piHi)
  let alpha := lower (divN (sq j) 6)
  pure (factor, lowerB, alpha)

/-- `set_angles` with the `sum_clip` flag of the tree. -/
def setAnglesK (clip : Bool) (box : Box) : Option (SrIval × SrIval × SrIval) :=
  if clip then setAnglesClip box else setAngles box

/-- Python `AffinePath.__init__` followed by `set_angles` (`clip`: the `sum_clip` flag). -/
def mkPath (box : Box) (pts : List V3) (sign : ℤ) (step slope : SrIval) (aux : Option SrIval)
    (clip : Bool) : Option Path := do
  let H0 ← div box.hd0 box.B0
  let H1 ← div box.hd1 box.B1
  let H2 ← div box.hd2 box.B2
  let P0 ← div (mulInt sign box.pd0) box.B0
  let P1 ← div (mulInt sign box.pd1) box.B1
  let P2 ← div (mulInt sign box.pd2) box.B2
  let H : V3 := ⟨H0, H1, H2⟩
  let P : V3 := ⟨P0, P1, P2⟩
  let verts := pts.map fun x =>
    let U := dot3 x P
    let T := dot3 x H
    ({ U := U, T := T, A := add (sum3 x) (mul step U), Z := add T (mul slope U) } : Vert)
  let ss := mulInt sign step
  let base : V3 := ⟨add box.B0 (mul ss box.pd0), add box.B1 (mul ss box.pd1),
    add box.B2 (mul ss box.pd2)⟩
  let M := posMaxL [H0, H1, H2]
  let r := posMaxL [neg H0, neg H1, neg H2]
  let ends ← verts.mapM fun x => do
    let w := add box.h (mul (mul box.C M) x.Z)
    let w0 := sub box.h (mul (mul box.C r) x.Z)
    if !(decide (0 < w.lo) && decide (0 < w0.lo)) then none else
    let lo ← div (mul box.C (sub x.T (mul M x.A))) w
    let hi ← div (mul box.C (add x.T (mul r x.A))) w0
    pure (lo.lo, hi.hi)
  let low := ends.foldl (fun m e => min m e.1) 0
  let high := ends.foldl (fun m e => max m e.2) 0
  let left := pt low
  let right := pt high
  let okEnd (v : SrIval) : Bool :=
    (weightsOf base box.hd box.pd sign slope v).allPos && decide (0 < (add step (mul v slope)).lo)
  if !(okEnd left && okEnd right) then none else
  let (factor, lowerB, alpha) ← setAnglesK clip box
  pure ⟨box, sign, step, slope, H, P, verts, base, left, right, factor, lowerB, alpha, aux⟩

/-- Python `AffinePath.horizontal(ends, gamma)` for the main path; `Auxiliary.horizontal`
(`limit².lower()`) for a guide path. -/
def Path.horizontal (p : Path) (ends : List SrIval) (gamma : SrIval) : Option SrIval :=
  match p.aux with
  | some limit => some (lower (sq limit))
  | none => do
    let b := posMaxL [neg (sub p.P.i0 (mul gamma p.H.i0)), neg (sub p.P.i1 (mul gamma p.H.i1)),
      neg (sub p.P.i2 (mul gamma p.H.i2))]
    let loss (v : SrIval) : Option SrIval :=
      let support := posMaxL (p.verts.map fun x =>
        add (sub x.U (mul gamma x.T)) (mul b (add x.A (mul v x.Z))))
      div (add (mul p.box.C support) (mul (mul gamma p.box.h) v)) (p.rate v)
    let ls ← ends.mapM loss
    let d := ls.foldl (fun m I => max m I.hi) (ls.headD (pt 0)).hi
    pure (lower (mul (sub p.box.R (pt d)) p.box.L))

/-- Python `Cap.angles(f)` with `edges = True`: `(c, ratio)`. -/
def Path.angles (p : Path) (f : SrIval) : Option (SrIval × SrIval) := do
  if !(decide (0 < f.lo) && decide (f.lo ≤ srTick)) then none else
  let b := lower (mul p.lowerB (addI (divN f 6) 1))
  let limit := if 13 * srTick / 100 < p.box.X.lo then ofQ 210 1000 else ofQ 291 1000
  let rf ← sqrt f
  let c := minLo (mul rf b) [limit]
  let ratio := upper (← div p.factor b)
  pure (c, ratio)

/-- Python `Radial.boosted(guide, ends, gamma)`: `(f, credit)`; `p` is the main path and
`g` the guide (`g.aux = some limit`). -/
def Path.boosted (p g : Path) (ends : List SrIval) (gamma : SrIval) :
    Option (SrIval × SrIval) := do
  let limit ← g.aux
  let f ← p.horizontal ends gamma
  if f.lo ≤ (sq limit).hi || srTick < f.lo then pure (f, ofI 0) else
  let root := lower (← sqrt f)
  let u0 := g.step
  let Z := limit
  let rates := ends.map p.rate
  let lo := rates.foldl (fun m I => min m I.lo) (rates.headD (pt 0)).lo
  let hi := rates.foldl (fun m I => max m I.hi) (rates.headD (pt 0)).hi
  let B := mul u0 (posMaxL [sub (mul gamma p.H.i0) p.P.i0, sub (mul gamma p.H.i1) p.P.i1,
    sub (mul gamma p.H.i2) p.P.i2])
  let b := lower (divN (add B (← div u0 (pt hi))) 2)
  if srTick ≤ b.lo then pure (ofI 2, ofI 0) else
  let z := lower (add Z (← div (sub root Z) (isub 1 b)))
  if srTick < z.lo then pure (ofI 2, ofI 0) else
  let ratio := lower (isub 1 (← div Z z))
  if (isub 1 (mul (lower B) ratio)).hi ≤ 0 then pure (ofI 2, ofI 0) else
  let den0 := isub 1 (mul (lower B) ratio)
  let den := if den0.lo ≤ 0 then ofI 1 else den0
  let credit ← div (mul (mul (mul u0 ratio) (pt lo)) f) (mul p.box.L den)
  pure (lower (sq z), lower credit)

/-! ## §3. The plane and the corners (`tangent_line`, `corners(edges=True)`) -/

/-- One step of the `tangent_line` search for `plus` (`t = h + 1/den`, `den = 2^i`;
`h ← t` if the test passes). -/
def tlStep (alpha d U h : SrIval) (den : ℤ) : Option SrIval := do
  let t := add h (divN (ofI 1) den)
  let q ← div (mul (addI (mul (mulInt 3 alpha) (sq t)) 1) d) U
  let v := sub (add d (mul (mul (mulInt 2 alpha) (sq t)) t)) q
  pure (if v.hi ≤ 0 then t else h)

def tlLoop (alpha d U : SrIval) : SrIval → List ℤ → Option SrIval
  | h, [] => some h
  | h, i :: is => do tlLoop alpha d U (← tlStep alpha d U h i) is

/-- Python `tangent_line(c, U, d, gap, alpha, plus)`: `(C, D)`. -/
def tangentLine (c U d gap alpha : SrIval) (plus : Bool) : Option (SrIval × SrIval) := do
  let h ← if 0 ≤ d.lo then do
      let q ← div (mulInt 3 (sub gap (mul c d))) (isub 1 c)
      let h1 := minLo (divN (add (mulInt 4 d) q) 7) [ofQ 75 100]
      pure (pt (max 0 h1.lo))
    else if plus then tlLoop alpha d U (ofI 0) [1, 2, 4, 8, 16, 32, 64, 128]
    else pure (ofI 0)
  let a := lower (addI (mul (mulInt 3 alpha) (sq h)) 1)
  let b := upper (mul (mul (mulInt 2 alpha) (sq h)) h)
  let dU ← div d U
  let D := max (← div (add d b) a).hi dU.hi
  pure (lower (mul c a), if d.hi < 0 && !plus then dU else pt D)

/-- `F_i(x) = x(2s_i − x)/(e t_i)` of (7), with the domain check. -/
def cornerF (box : Box) (i : ℕ) (x : SrIval) : Option SrIval :=
  if 0 ≤ x.lo && 0 < (sub (box.s.get i) x).lo then
    div (mul x (sub (mulInt 2 (box.s.get i)) x)) (mul box.e (box.t.get i))
  else none

/-- The largest permitted coefficient on axis `i` at `e + z`. -/
def cornerAxis (box : Box) (i : ℕ) (z : SrIval) : Option SrIval := do
  if !(decide (0 ≤ z.lo) && decide (0 < (sub (sub (box.s.get i) box.e) z).lo)) then none else
  let q ← div (mul z (sub (sub (box.t.get i) box.e) z)) (mul box.e (box.t.get i))
  pure (lower (← div q (addI q 1)))

/-- The permitted `W_j` at the mixed point `x_i = x, x_j = e − x`, given `W_i = Wi`. -/
def cornerEdge (box : Box) (i j : ℕ) (Wi x : SrIval) : Option SrIval := do
  let e := box.e
  if !(decide (0 < x.lo) && decide (0 < (sub e x).lo)) then none else
  let ti := box.t.get i
  let tj := box.t.get j
  let a ← inv ti
  let b ← inv tj
  let c ← inv (sub e x)
  let num := sub (mul x (add a b)) (mul (mul Wi x) (add c a))
  pure (lower (← div num (addI (← div x tj) 1)))

/-- The `edges.md` six-step intercept iteration `V ↦ e + C(H0/(1−V) − shift)`. -/
def edgeIter (e C H0 shift : SrIval) : ℕ → SrIval → Option SrIval
  | 0, V => some V
  | n + 1, V => do edgeIter e C H0 shift n (add e (mul C (sub (← div H0 (isub 1 V)) shift)))

/-- The `edges.md` branch of `corners` (minus case, short-axis switch): returns `W_1`. -/
def cornerEdges (box : Box) (c U d C D T X p : SrIval) : Option SrIval := do
  let e := box.e
  let W1 ← cornerEdge box 0 1 (ofI 0) p
  if 0 ≤ X.hi then
    let z ← div (mul C (sub (mul D e) T)) (isub 1 (mul C D))
    pure (minLo W1 [← cornerAxis box 1 z])
  else
    let H0 := neg X
    let split := decide (0 < d.lo)
    if split && !(C.lo == c.lo && decide (D.hi < 0) && decide (srTick ≤ U.lo)) then none else
    let shift := if split then neg d else D
    let V ← edgeIter e C H0 shift 6 e
    let q := isub 1 V
    let r ← div (mul C H0) (sq q)
    if !(decide (0 < (sub q C).lo) && decide (0 < (isub 1 r).lo) && decide (0 < (sub V e).lo)) then
      none else
    if !(decide (0 ≤ (sub (sub (add (isub 1 e) (mul C shift)) C) H0).lo)) then none else
    let W1 := minLo W1 [← cornerAxis box 1 (sub V e)]
    let b0 := if split then H0 else p
    let t0 := sub V (← div (mul b0 (addI (← div C q) 1)) (isub 1 r))
    let t0 ← if split then do
        pure (minLo t0 [← div (sub (sub e H0) (mul c shift)) (isub 1 (mul c shift))])
      else pure t0
    if !(decide (0 < t0.lo) && decide (0 < (isub 1 t0).lo)) then none else
    let F0 ← cornerF box 0 b0
    let F1 ← cornerF box 1 t0
    pure (minLo W1 [isub 1 (← div (isub 1 F0) F1)])

/-- Python `corners(box, c, U, d, plus, alpha, edges=True)`: the coefficients `W`. -/
def corners (box : Box) (c U d : SrIval) (plus : Bool) (alpha : SrIval) : Option V3 := do
  let e := box.e
  let sign : ℤ := if plus then 1 else -1
  let X := mulInt sign box.X
  let (C, D) ← tangentLine c U (mulInt sign d) (sub e X) alpha plus
  let T := add X D
  if !(decide (0 < e.lo) && decide (0 < C.lo) && decide (0 < (isub 1 C).lo) &&
       decide (0 < (isub 1 D).lo) && decide (0 < (addI D 1).lo) && decide (0 < (sub e T).lo) &&
       decide (0 < (add e T).lo)) then none else
  let za ← div (mul C (sub e T)) (isub 1 C)
  let Wa ← cornerAxis box (if plus then 0 else 2) za
  let W0 := if plus then Wa else ofI 0
  let W2a := if plus then ofI 0 else Wa
  let W2b := minLo W2a [← cornerEdge box 0 2 W0 (divN (add e (mulInt sign T)) 2)]
  let BT := sub T (mul D e)
  let (W1, W2) ← if 0 < BT.lo then do
      let p ← div BT (isub 1 D)
      if plus then
        pure (minLo (ofI 0) [← cornerEdge box 0 1 W0 p], W2b)
      else
        pure (ofI 0, minLo W2b [← cornerEdge box 1 2 (ofI 0) (sub e p)])
    else do
      let p ← div (sub (mul D e) T) (addI D 1)
      if !(decide (0 < p.lo)) then none else
      if plus then
        let z ← div (mul C (sub (mul D e) T)) (isub 1 (mul C D))
        let W1 ← cornerAxis box 1 z
        pure (W1, minLo W2b [← cornerEdge box 1 2 W1 (sub e p)])
      else
        pure (← cornerEdges box c U d C D T X p, W2b)
  if !(decide (W0.hi < srTick) && decide (W1.hi < srTick) && decide (W2.hi < srTick)) then none else
  let Fc0 ← cornerF box 0 cutI
  let Fc2 ← cornerF box 2 cutI
  if !(decide (srTick ≤ (mul (isub 1 W0) Fc0).lo) && decide (srTick ≤ (mul (isub 1 W2) Fc2).lo)) then
    none else
  pure ⟨W0, W1, W2⟩

/-! ## §4. The final three rows (`planes`, `valid`, `dual`) -/

/-- Integer 3×3 matrix rows and right side (ticks). -/
structure Rows where
  m0 : ℤ × ℤ × ℤ
  m1 : ℤ × ℤ × ℤ
  m2 : ℤ × ℤ × ℤ
  r0 : ℤ
  r1 : ℤ
  r2 : ℤ
  deriving Repr

/-- One cyclic row `(k, i, j)` of `planes`: `(v_k, v_i, v_j, rhs_k)`. -/
def planeRow (Wk Wi Wj nk ni nj : SrIval) : Option (ℤ × ℤ × ℤ × ℤ) := do
  let x := add (mul (sub Wi Wk) nj) (mul (sub Wj Wk) ni)
  let vk := max (sub (isub 2 Wi) Wj).hi (← div x nk).hi
  let vj := (sub Wi Wj).hi
  let vi := (sub Wj Wi).hi
  pure (vk, vi, vj, (add (mul Wi nj) (mul Wj ni)).lo)

/-- Python `planes(n, W)`: row `k` has entries `(M_k0, M_k1, M_k2)`. -/
def planes (n W : V3) : Option Rows := do
  -- (k,i,j) = (0,1,2)
  let (a0, a1, a2, r0) ← planeRow W.i0 W.i1 W.i2 n.i0 n.i1 n.i2
  -- (k,i,j) = (1,2,0): entries (v1, v2, v0)
  let (b1, b2, b0, r1) ← planeRow W.i1 W.i2 W.i0 n.i1 n.i2 n.i0
  -- (k,i,j) = (2,0,1): entries (v2, v0, v1)
  let (c2, c0, c1, r2) ← planeRow W.i2 W.i0 W.i1 n.i2 n.i0 n.i1
  pure ⟨(a0, a1, a2), (b0, b1, b2), (c0, c1, c2), r0, r1, r2⟩

/-- Python `valid(y, M, rhs, cap, v)`: `Σ_r v_r M_rc ≤ UNIT·y_c.lo` for each column `c`,
and `Σ v_r rhs_r > UNIT·cap.hi`, for a nonnegative integer multiplier `v`. -/
def valid (y : V3) (M : Rows) (cap : SrIval) (v0 v1 v2 : ℤ) : Bool :=
  decide (0 ≤ v0) && decide (0 ≤ v1) && decide (0 ≤ v2) &&
  decide (v0 * M.m0.1 + v1 * M.m1.1 + v2 * M.m2.1 ≤ unitZ * y.i0.lo) &&
  decide (v0 * M.m0.2.1 + v1 * M.m1.2.1 + v2 * M.m2.2.1 ≤ unitZ * y.i1.lo) &&
  decide (v0 * M.m0.2.2 + v1 * M.m1.2.2 + v2 * M.m2.2.2 ≤ unitZ * y.i2.lo) &&
  decide (unitZ * cap.hi < v0 * M.r0 + v1 * M.r1 + v2 * M.r2)

/-- A dual certificate: `direct θ v` (`len 2`) or `inter θ u u'` (`len 3`). -/
inductive Spec
  | direct (theta v0 v1 v2 : ℤ)
  | inter (theta u0 u1 u2 w0 w1 w2 : ℤ)
  deriving Repr

def Spec.theta : Spec → ℤ
  | .direct t .. => t
  | .inter t .. => t

/-- Python `dual(move, ends, W, data)` for the two ends `lo, hi`, with radial `credit`
subtracted from the cost. -/
def dual (p : Path) (credit lo hi : SrIval) (W : V3) (s : Spec) : Bool :=
  let theta := ofQ s.theta unitZ
  let y : V3 := ⟨add p.box.B0 (mul theta p.box.hd0), add p.box.B1 (mul theta p.box.hd1),
    add p.box.B2 (mul theta p.box.hd2)⟩
  y.allPos &&
  let nLo := p.weights lo
  let nHi := p.weights hi
  let cLo := sub (p.cost lo theta) credit
  let cHi := sub (p.cost hi theta) credit
  match s with
  | .direct _ v0 v1 v2 =>
    (match planes nLo W with
     | some M => valid y M cLo v0 v1 v2
     | none => false) &&
    (match planes nHi W with
     | some M => valid y M cHi v0 v1 v2
     | none => false)
  | .inter _ u0 u1 u2 w0 w1 w2 =>
    match planes y W with
    | some M => valid nLo M cLo u0 u1 u2 && valid nHi M cHi w0 w1 w2
    | none => false

end Sr2Cap
end Modular
end APSPResearch
