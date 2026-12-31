/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapForms of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactIval
import Submission.Egret.ModCkE
set_option maxHeartbeats 1800000

/-!
# the cap checker (part 1): spectral forms and the box enclosure of the cap checker (ModSr2CapForms)

Computable port of `brief.py` §4 (lines ~572–800): the outward interval
helpers on top of `SrIval` (`TICK = 10^14`), the homogeneous ternary forms of `forms(axes, scales)`
(as `Ck.E` expressions), their restriction to a subtriangle (a cone `Cone3`, Python `restrict`),
and `enclose`, which turns the forms on a subtriangle into a `Sr2Cap.Box` of interval enclosures.

## Conventions (exactly as brief.py)

* An interval `I : SrIval` encloses a real `x` iff `I.lo ≤ x·10^14 ≤ I.hi` (`SrIval.mem`).
* Every Python operation is mirrored by the operation with the *same rounding*, and Python's
  left-to-right association is kept, so that every certificate value tuned against brief.py
  is reproduced bit for bit. `need` failures (Python `Refine`) become `none`/`false`.
* Coefficients on a subtriangle are computed by Kronecker substitution (`kNum`), not by
  iterated `split_ij` (whose lazy kernel evaluation doubles in cost with every level). The
  coefficient multiset, hence every ratio bound, is exactly Python's.

## What `boxAt` certifies (for the cap checker)

Let `C` be the cone of a node (`Cone3.root` refined by `Cone3.child`) and `boxAt gs C = some B`
with `gs = formGroups ax s0 s1 s2`. For every `u ≥ 0, u ≠ 0` put `z = Σ_v u_v V_v` (a point of the
subtriangle). Every group of `gs` is `(d, den :: values)`, all coefficients of `den(z(u))` (as a
polynomial in `u`) are positive and each value `v` has `ratioHull v den d C = some I`,
so `den(z) > 0` and `I.mem (v(z)/den(z))`. The fields of `B` are these enclosures (cap.md §§3, 5):

| field | ratio at `z` |
|---|---|
| `C`   | point `-(lo of slack/den)`, an upper bound for `−slack/den` |
| `B i` | `scales i / scales 0` |
| `s i` | `S_i / S_1` (`S_1/S_1 = 1` is checked exactly) |
| `e`   | `E/S_1`, `t i = T_i / S_1`, `X = (S_0 − S_2)/S_1` |
| `hd`  | `(a0+2a1−a2, −(a0+2a1+a2), a2+2a1−a0)/(4 a1)` |
| `pd`  | `p − a·hd` with `p = (2δ(T2+T0), 2δ(T0−T2), −2δ(T2+T0))/(4a1)` and `a ∈ g2 δ/(hform T1)` |
| `L`   | `E·T0T1T2 / (δ² S_1²)` |
| `h`   | `hform / (16 E a1²)` |
| `R`   | `u − a²·h` with `u ∈ δ² A1 / (4 E T0T1T2 a1)` |

and `enclose` checks `C, e, L, h, R, B_i > 0`, `S_1/S_1 = 1` exactly and `s_i > e` (lower ends).
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open SrIval

/-! ## §1. Interval helpers (Python class `I`) -/

/-- The point interval `[x, x]` (raw ticks). -/
def pt (x : ℤ) : SrIval := ⟨x, x⟩

/-- Python `I(n)` for an integer `n`. -/
def ofI (n : ℤ) : SrIval := ⟨n * srTick, n * srTick⟩

/-- Python `I(a)/b` for integers `a` and `b > 0` (`= I(Q(a,b))`). -/
def ofQ (a b : ℤ) : SrIval := ⟨srFloorDiv (a * srTick) b, srCeilDiv (a * srTick) b⟩

/-- Python `I + int`. -/
def addI (I : SrIval) (n : ℤ) : SrIval := ⟨I.lo + n * srTick, I.hi + n * srTick⟩

/-- Python `int - I`. -/
def isub (n : ℤ) (I : SrIval) : SrIval := ⟨n * srTick - I.hi, n * srTick - I.lo⟩

/-- Python `I / int` for a positive integer literal. -/
def divN (I : SrIval) (b : ℤ) : SrIval := ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩

/-- Python `positive_max(a, b, …)`: the point `max(0, max his)`. -/
def posMaxL (l : List SrIval) : SrIval := pt (l.foldl (fun m I => max m I.hi) 0)

/-- Python `min_lo(a, b, …)`. -/
def minLo (a : SrIval) (l : List SrIval) : SrIval := pt (l.foldl (fun m I => min m I.lo) a.lo)

/-- `π < 22/7` as an interval (`PI_HI`). -/
def piHi : SrIval := ofQ 22 7

/-- The clipping cut `.724` (`CUT`). -/
def cutI : SrIval := ofQ 724 1000

/-! ## §2. The spectral forms as expressions (`forms(axes, scales)`)

The forms are `Ck.E` trees in the variables `var 0, var 1, var 2` = `z0, z1, z2`; `E.eval` gives
their meaning in any commutative ring. -/

open Ck

def eK (c : ℤ) : E := .const c
def eZ (i : ℕ) : E := .var i
def eAdd (a b : E) : E := .add a b
def eSub (a b : E) : E := .sub a b
def eMul (a b : E) : E := .mul a b
def eSq (a : E) : E := .mul a a
/-- `k · a`. -/
def eSc (k : ℤ) (a : E) : E := .mul (.const k) a
def eSum3 (a b c : E) : E := .add (.add a b) c

/-- Primitive integer axes `(l, w, r, m, d, p, c)` (Python `primitive([*axes, 1])`, so the
original rational axes are these divided by `c`). -/
structure Axes where
  l : ℤ
  w : ℤ
  r : ℤ
  m : ℤ
  d : ℤ
  p : ℤ
  c : ℤ
  deriving Repr, DecidableEq

/-- Support and array checks of `forms`. -/
def Axes.ok (a : Axes) : Bool :=
  decide (0 < a.d) && decide (0 < a.r) && decide (a.d < a.m)
/-- `tot = z0+z1+z2`. -/
def fTot : E := eSum3 (eZ 0) (eZ 1) (eZ 2)
/-- `δ = (tot−z0)(tot−z1)(tot−z2)`. -/
def fDelta : E := eMul (eMul (eSub fTot (eZ 0)) (eSub fTot (eZ 1))) (eSub fTot (eZ 2))
/-- `S_i = tot·z_i·(tot − z_i)`. -/
def fS (i : ℕ) : E := eMul (eMul fTot (eZ i)) (eSub fTot (eZ i))
/-- `E = 2 z0 z1 z2`. -/
def fE : E := eMul (eMul (eSc 2 (eZ 0)) (eZ 1)) (eZ 2)
/-- `T_i = 2S_i − E`. -/
def fT (i : ℕ) : E := eSub (eSc 2 (fS i)) fE
/-- `T0T1T2`. -/
def fTriples : E := eMul (eMul (fT 0) (fT 1)) (fT 2)
/-- `A_k = 4S_k²T_iT_j − E T_k (T_i+T_j)²` for cyclic `(k,i,j)`. -/
def fA (k i j : ℕ) : E :=
  eSub (eMul (eMul (eSc 4 (eSq (fS k))) (fT i)) (fT j)) (eMul (eMul fE (fT k)) (eSq (eAdd (fT i) (fT j))))
def fA0 : E := fA 0 1 2
def fA1 : E := fA 1 2 0
def fA2 : E := fA 2 0 1
/-- `hform = 2T0A0 + 2T2A2 − T1A1`. -/
def fH : E := eSub (eAdd (eMul (eSc 2 (fT 0)) fA0) (eMul (eSc 2 (fT 2)) fA2)) (eMul (fT 1) fA1)
/-- `g2 = 2(T2A2 − T0A0)`. -/
def fG2 : E := eSc 2 (eSub (eMul (fT 2) fA2) (eMul (fT 0) fA0))
def fa0 : E := eMul (fT 1) (fT 2)
def fa1 : E := eMul (fT 0) (fT 2)
def fa2 : E := eMul (fT 0) (fT 1)

/-- `J = 2pδ − Σ b_i S_i` with `b = (2c, 2w−m, 2l−r−d)`. -/
def fJ (ax : Axes) : E :=
  eSub (eSc (2 * ax.p) fDelta)
    (eSum3 (eSc 0 (fS 0)) (eSc (2 * ax.w - ax.m) (fS 1)) (eSc (2 * ax.l - ax.r - ax.d) (fS 2)))

/-- `[den, slack]` of group 0: `slack = J²H·T0T1T2·m0m1m2 − V·G`, `den = G·E·T0T1T2·s0²`. -/
def fSlackDen (ax : Axes) (s0 s1 s2 : ℤ) : E × E :=
  let m0 := s1 + s2; let m1 := s2 + s0; let m2 := s0 + s1
  let g0 := ax.r + ax.m - ax.d; let g1 := ax.r + ax.d; let g2 := ax.m
  let H := eSum3 (eSc m0 (fT 0)) (eSc m1 (fT 1)) (eSc m2 (fT 2))
  -- CYCLIC (k,i,j) = (0,1,2), (1,2,0), (2,0,1)
  let G := eSum3 (eSc (g0 ^ 2 * m1 * m2) (eMul (fT 1) (fT 2)))
    (eSc (g1 ^ 2 * m2 * m0) (eMul (fT 2) (fT 0))) (eSc (g2 ^ 2 * m0 * m1) (eMul (fT 0) (fT 1)))
  let q := s0 * s1 + s1 * s2 + s2 * s0
  let V := eSub (eSum3 (eSc (m1 * m2) (eMul (eMul (fT 1) (fT 2)) (eSq (fS 0))))
      (eSc (m2 * m0) (eMul (eMul (fT 2) (fT 0)) (eSq (fS 1))))
      (eSc (m0 * m1) (eMul (eMul (fT 0) (fT 1)) (eSq (fS 2)))))
    (eSc q (eMul fE fTriples))
  let lhs := eMul (eMul (eSq (fJ ax)) H) (eSc (m0 * m1 * m2) fTriples)
  (eMul G (eSc (s0 ^ 2) (eMul fE fTriples)), eSub lhs (eMul V G))

/-- The eight groups of `forms(axes, scales)` as `(degree, den :: values)`:

0. `[den, slack]` (18; Python stores `(slack, den)` and calls `bound(slack, den)`);
1. `[s0, s0, s1, s2]` (0);
2. `[S1, S0, S1, S2, E, T0, T1, T2, S0−S2]` (3);
3. `[4a1, a0+2a1−a2, −(a0+2a1+a2), a2+2a1−a0, 2δ(T2+T0), 2δ(T0−T2)]` (6);
4. `[δ²S1², E·T0T1T2]` (12);
5. `[16E a1², hform]` (15);
6. `[4E·T0T1T2·a1, δ²A1]` (18);
7. `[hform·T1, g2·δ]` (18).

Here `mass k = s_i + s_j` for cyclic `(k,i,j)`, `g = (r+m−d, r+d, m)`, `H = Σ mass_i T_i`,
`G = Σ_cyc g_k² mass_i mass_j T_i T_j`, `q = Σ_cyc s_i s_j`,
`V = Σ_cyc mass_i mass_j T_i T_j S_k² − q·E·T0T1T2`, `a0 = T1T2, a1 = T0T2, a2 = T0T1`. -/
def formGroups (ax : Axes) (s0 s1 s2 : ℤ) : List (ℕ × List E) :=
  let sd := fSlackDen ax s0 s1 s2
  [ (18, [sd.1, sd.2]),
    (0, [eK s0, eK s0, eK s1, eK s2]),
    (3, [fS 1, fS 0, fS 1, fS 2, fE, fT 0, fT 1, fT 2, eSub (fS 0) (fS 2)]),
    (6, [eSc 4 fa1, eSub (eAdd fa0 (eSc 2 fa1)) fa2, eSc (-1) (eAdd (eAdd fa0 (eSc 2 fa1)) fa2),
         eSub (eAdd fa2 (eSc 2 fa1)) fa0,
         eMul (eSc 2 fDelta) (eAdd (fT 2) (fT 0)), eMul (eSc 2 fDelta) (eSub (fT 0) (fT 2))]),
    (12, [eMul (eSq fDelta) (eSq (fS 1)), eMul fE fTriples]),
    (15, [eMul (eSc 16 fE) (eSq fa1), fH]),
    (18, [eMul (eSc 4 (eMul fE fTriples)) fa1, eMul (eSq fDelta) fA1]),
    (18, [eMul fH (fT 1), eMul fG2 fDelta]) ]

/-! ## §3. Cones and Kronecker coefficients

A cone is the triple of its vertices in the original coordinates (natural numbers). Python
`restrict(fs, i, j)` (new vertex `j` = midpoint of `e_i, e_j`, all coefficients scaled by `2^d`)
is `Cone3.child i j`: vertex `j` becomes `V_i + V_j` and the other two are doubled, so the forms on
the subtriangle are `f(Σ_v u_v V_v)` exactly as in brief.py.

`kNum (e, b1) d V` encodes the coefficients of the homogeneous degree-`d` polynomial
`u ↦ e(Σ_v u_v V_v)`, listed by the monomials `u0^a u1^b u2^(d−a−b)` with `a` outer, `b` inner and
`a + b ≤ d` (Python `keys(d)` order), by evaluating at the Kronecker point
`u = (K^(d+1), K, 1)`, `K = 2^W`, `2^(W−1) > ℓ¹`-bound, and reading balanced base-`K` digits (`ratioHull`, `nonnegAt`). -/

/-- A point with natural coordinates. -/
structure Vx where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving Repr, DecidableEq

def Vx.get (v : Vx) : ℕ → ℕ
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

def Vx.add (v w : Vx) : Vx := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩
def Vx.dbl (v : Vx) : Vx := ⟨2 * v.x, 2 * v.y, 2 * v.z⟩

/-- A cone `(V_0, V_1, V_2)`. -/
structure Cone3 where
  v0 : Vx
  v1 : Vx
  v2 : Vx
  deriving Repr, DecidableEq

def Cone3.root : Cone3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

def Cone3.vert (C : Cone3) : ℕ → Vx
  | 0 => C.v0
  | 1 => C.v1
  | _ => C.v2

/-- Python `restrict(·, i, j)`: vertex `j` becomes `V_i + V_j`, the others are doubled. -/
def Cone3.child (C : Cone3) (i j : ℕ) : Cone3 :=
  let w (k : ℕ) : Vx := if k = j then (C.vert i).add (C.vert j) else (C.vert k).dbl
  ⟨w 0, w 1, w 2⟩

/-- `ℓ¹` norm of the coordinate `z_k = Σ_v u_v V_{v,k}`. -/
def Cone3.colSum (C : Cone3) (k : ℕ) : ℕ := C.v0.get k + C.v1.get k + C.v2.get k

/-- The Kronecker point `z_k = V_{0,k} K^(d+1) + V_{1,k} K + V_{2,k}`. -/
def Cone3.kpt (C : Cone3) (K d : ℕ) (k : ℕ) : ℤ :=
  ((C.v0.get k * K ^ (d + 1) + C.v1.get k * K + C.v2.get k : ℕ) : ℤ)

/-! ## §4. The box (`enclose`) -/

structure Box where
  C : SrIval
  B0 : SrIval
  B1 : SrIval
  B2 : SrIval
  s0 : SrIval
  s1 : SrIval
  s2 : SrIval
  t0 : SrIval
  t1 : SrIval
  t2 : SrIval
  e : SrIval
  X : SrIval
  h : SrIval
  R : SrIval
  hd0 : SrIval
  hd1 : SrIval
  hd2 : SrIval
  pd0 : SrIval
  pd1 : SrIval
  pd2 : SrIval
  L : SrIval
  deriving Repr, DecidableEq

/-- A form with its precomputed `ℓ¹`-bound base `b1 = e.bnd (fun _ => 1)` (checked once per
tree by `groupsWF`). -/
abbrev FT := E × ℕ

/-- The largest column sum of the cone (`ℓ¹` bound of every `z_k`). -/
def Cone3.maxCol (C : Cone3) : ℕ := max (C.colSum 0) (max (C.colSum 1) (C.colSum 2))

/-- The Kronecker number of `e` (degree `d`, bound base `b1`) on the cone `C`: `(W, M)` with
`K = 2^W`, `2^(W−1) > b1·m^d ≥ ℓ¹` of the coefficients (`m = C.maxCol`), and
`M = e(kpt) + Σ_{p < (d+1)²} 2^(W−1) K^p ≥ 0`, so that the coefficient of `u0^a u1^b u2^(d−a−b)`
is the base-`K` digit of `M` at position `a(d+1)+b` minus `2^(W−1)`. -/
def kNum (f : FT) (d : ℕ) (C : Cone3) : ℕ × ℕ :=
  let W := Nat.log2 (f.2 * C.maxCol ^ d) + 2
  let K := 2 ^ W
  let bias : ℕ := 2 ^ (W - 1) * ((K ^ ((d + 1) * (d + 1)) - 1) / (K - 1))
  (W, (f.1.evalZ (C.kpt K d) + bias).toNat)

/-- `⌊T·(x−hx)/(y−hy)⌋, ⌈T·(x−hx)/(y−hy)⌉` for raw digits with `y > hy` (`T = 10^14`), using
only natural-number operations (Python `TICK*a//b`, `-((-TICK*a)//b)`). -/
def ratTick (hx hy x y : ℕ) : ℤ × ℤ :=
  let b := Nat.sub y hy
  if Nat.ble hx x then
    let n := Nat.mul 100000000000000 (Nat.sub x hx)
    (Int.ofNat (Nat.div n b), Int.ofNat (Nat.div (Nat.add n (Nat.sub b 1)) b))
  else
    let n := Nat.mul 100000000000000 (Nat.sub hx x)
    (Int.negOfNat (Nat.div (Nat.add n (Nat.sub b 1)) b), Int.negOfNat (Nat.div n b))

/-- The valid digit positions `f = a(d+1) + b` (`a + b ≤ d`) of a degree-`d` form. -/
def validPos (d : ℕ) : List ℕ :=
  (List.range ((d + 1) * (d + 1))).filter (fun f => f / (d + 1) + f % (d + 1) ≤ d)

/-- The base-`2^W` digit of `M` at position `f` (`m = 2^W − 1`). -/
def digit (W m M f : ℕ) : ℕ := Nat.land (Nat.shiftRight M (W * f)) m

/-- The hull of the digit-ratio enclosures over the positions `fs`; `none` if `fs` is empty or
some denominator digit is `≤ hd` (a nonpositive coefficient). -/
def hullList (Wn Wd mn md hn hd Mn Md : ℕ) : List ℕ → Option (ℤ × ℤ)
  | [] => none
  | f :: fs =>
    let y := digit Wd md Md f
    if Nat.blt hd y then
      let r := ratTick hn hd (digit Wn mn Mn f) y
      match fs with
      | [] => some r
      | _ :: _ =>
        match hullList Wn Wd mn md hn hd Mn Md fs with
        | some (lo, hi) => some (min r.1 lo, max r.2 hi)
        | none => none
    else none

/-- Python `bound(num, den)` on the cone `C`: the hull of the ratios of corresponding
coefficients of `num(z(u))` and `den(z(u))` (degree `d`), all `den` coefficients positive. -/
def ratioHull (num den : FT) (d : ℕ) (C : Cone3) : Option SrIval :=
  let (Wn, Mn) := kNum num d C
  let (Wd, Md) := kNum den d C
  match hullList Wn Wd (2 ^ Wn - 1) (2 ^ Wd - 1) (2 ^ (Wn - 1)) (2 ^ (Wd - 1)) Mn Md
    (validPos d) with
  | some (lo, hi) => some ⟨lo, hi⟩
  | none => none

/-- Every coefficient of `e(z(u))` (degree `d`) on the cone `C` is `≥ 0`. -/
def nonnegAt (e : FT) (d : ℕ) (C : Cone3) : Bool :=
  let (W, M) := kNum e d C
  (validPos d).all fun f => Nat.ble (2 ^ (W - 1)) (digit W (2 ^ W - 1) M f)

/-- Ratio enclosures of one group `(d, den :: values)` on the cone `C`. -/
def rowB (C : Cone3) : ℕ × List FT → Option (List SrIval)
  | (_, []) => none
  | (d, den :: vals) => vals.mapM (fun v => ratioHull v den d C)

/-- Python `enclose(restrict(…))`: the box on the cone `C`. -/
def boxAt (gs : List (ℕ × List FT)) (C : Cone3) : Option Box :=
  match gs with
  | [g0, g1, g2, g3, g4, g5, g6, g7] =>
    match rowB C g0, rowB C g1, rowB C g2, rowB C g3, rowB C g4, rowB C g5, rowB C g6, rowB C g7 with
    | some [sl], some [B0, B1, B2], some [s0, S, s2, e, t0, t1, t2, X],
      some [h0, h1, h2, p0, p1], some [L], some [h], some [u], some [a] =>
      let C := pt (-sl.lo)
      let pd0 := sub p0 (mul a h0)
      let pd1 := sub p1 (mul a h1)
      let pd2 := sub (neg p0) (mul a h2)
      let R := sub u (mul (sq a) h)
      if 0 < C.lo && 0 < e.lo && 0 < L.lo && 0 < h.lo && 0 < R.lo &&
          0 < B0.lo && 0 < B1.lo && 0 < B2.lo &&
          S.lo == srTick && S.hi == srTick && e.hi < min s0.lo (min S.lo s2.lo) then
        some ⟨C, B0, B1, B2, s0, S, s2, t0, t1, t2, e, X, h, R, h0, h1, h2, pd0, pd1, pd2, L⟩
      else none
    | _, _, _, _, _, _, _, _ => none
  | _ => none

/-- Python's ordinary-triangle test on the cone `C`: every coefficient of `slack` is `≥ 0`. -/
def ordinaryAt (gs : List (ℕ × List FT)) (C : Cone3) : Bool :=
  match gs with
  | (d, [_, slack]) :: _ => nonnegAt slack d C
  | _ => false

/-- Python `forms(axes, scales)` checks: positive scales, axes support and `J ≥ 0`
coefficientwise on the whole triangle. -/
def formsOK (ax : Axes) (s0 s1 s2 : ℤ) : Bool :=
  ax.ok && decide (0 < s0) && decide (0 < s1) && decide (0 < s2) &&
  (fJ ax).hdeg == some 3 && nonnegAt (fJ ax, (fJ ax).bnd (fun _ => 1)) 3 Cone3.root

/-- The `ℓ¹` bound bases `e.bnd (fun _ => 1)` of all forms (to be emitted as literal data). -/
def bndTable (gs : List (ℕ × List E)) : List (List ℕ) :=
  gs.map fun g => g.2.map fun e => e.bnd (fun _ => 1)

/-- Attach the bound bases `bs` to the forms. -/
def attachB (gs : List (ℕ × List E)) (bs : List (List ℕ)) : List (ℕ × List FT) :=
  List.zipWith (fun g b => (g.1, List.zip g.2 b)) gs bs

/-- Once per tree: every form of `gs` is homogeneous of its group degree and carries its exact
bound base, and the shape (group and form counts) is that of `formGroups`. -/
def groupsWF (gs : List (ℕ × List FT)) : Bool :=
  gs.length == 8 && (gs.map (·.2.length)) == [2, 4, 9, 6, 2, 2, 2, 2] &&
  gs.all fun g => g.2.all fun f => f.1.hdeg == some g.1 && f.1.bnd (fun _ => 1) == f.2

end Sr2Cap
end Modular
end APSPResearch
