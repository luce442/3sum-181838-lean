/- The executable verification layer for the two angular polytopes.
All quantities are integers. Denominators of Cramer coordinates can have
either sign. An inequality is checked after multiplication by their square. -/
import Init
set_option autoImplicit false
namespace MinPlus38.Cert

def N : Int := 1000000000

structure Plane where
  x : Int
  y : Int
  u : Int
  d : Int

structure Weights where
  a : Int
  b : Int
  h : Int
  L : Int
  J : Int

structure Patch where
  D : Int
  c : Int
  l : Int
  r : Int
  kl : Int
  kr : Int
  a : Int
  b : Int
  f : Int

structure MatrixI where
  a : Int
  b : Int
  f : Int

def M : Int := N*N*N*N*N

def Patch.mat (P : Patch) (i j : Bool) : MatrixI :=
  let x := P.l*P.a+P.b*N
  let y := P.l*P.b+P.f*N
  let z := P.r*P.a-P.b*N
  let w := P.r*P.b-P.f*N
  let K := if i then P.kl else 0
  let L := if j then P.kr else 0
  let q := N*N*N*N
  ⟨P.a*q+K*x*x+L*z*z,P.b*q+K*x*y+L*z*w,P.f*q+K*y*y+L*w*w⟩

def Patch.corner (P : Patch) (m : MatrixI) (s v : Int) : Weights :=
  let det := m.a*m.f-m.b*m.b
  let E := P.D*det
  let W := N*(det-M*m.f) + M*m.b*v
  let Z := P.c*W + P.D*(m.a*v-m.b*N)*M
  ⟨N*((E+W)*N+s*Z),N*((E+W)*N-s*Z),2*N*N*W,
   E*(N*N+P.D*N+P.c*v),N*(W*N+s*Z+E*s*v)⟩

def Patch.ray (P : Patch) (s : Int) : Weights :=
  ⟨N+P.D+s*P.c,N+P.D-s*P.c,2*N,0,N+P.D+s*P.c⟩

structure RangeI where
  big : Int
  eps : Int
  small : Int
  lo : Int
  hi : Int
  elo : Int
  ehi : Int
  neg : Int
  pos : Int

structure Slope where
  σ : Int
  I : Int
  H : Int
  K : Int
  b : Int

def box (lo hi : Int) : List Plane :=
  [⟨1,0,0,0⟩,⟨-5,0,0,-12⟩,⟨0,1,0,0⟩,⟨0,-1,0,-2⟩,
   ⟨0,0,N,lo⟩,⟨0,0,-N,-hi⟩,⟨1,1,1,1⟩]

def upper (A : Slope) (l h t u v : Int) : List Plane :=
  let k := A.K
  box u v ++ [⟨N,0,-N,l⟩,⟨(N-k)*N,N*N,(N+k)*N,N*N-k*t⟩,
    ⟨(100*N-123*k)*N,100*N*N,(100*N+123*k)*N,100*N*N-k*(100*t+23*h+100*A.b)⟩]

def lower (A : Slope) (h t u v : Int) : List Plane :=
  box u v ++ [⟨-N,0,N,-h⟩,⟨(N-A.H)*N,N*N,(N+A.H)*N,N*N-(A.H-A.K)*h-A.K*t⟩]

def Plane.det (a b c : Plane) : Int :=
  a.x*(b.y*c.u-b.u*c.y)+a.y*(b.u*c.x-b.x*c.u)+a.u*(b.x*c.y-b.y*c.x)

def meet (a b c : Plane) : Plane :=
  ⟨a.d*(b.y*c.u-b.u*c.y)+b.d*(c.y*a.u-c.u*a.y)+c.d*(a.y*b.u-a.u*b.y),
   a.d*(b.u*c.x-b.x*c.u)+b.d*(c.u*a.x-c.x*a.u)+c.d*(a.u*b.x-a.x*b.u),
   a.d*(b.x*c.y-b.y*c.x)+b.d*(c.x*a.y-c.y*a.x)+c.d*(a.x*b.y-a.y*b.x),
   a.det b c⟩

def contains (p a : Plane) : Bool :=
  decide (0 ≤ p.d*(a.x*p.x+a.y*p.y+a.u*p.u-a.d*p.d))

def loss (x d lo hi : Int) : Int :=
  let k := x*(d-x)
  N*x*d + (if k < 0 then hi else lo)*k

def Weights.pos (W : Weights) : Bool := decide (0 < W.a ∧ 0 < W.b ∧ 0 < W.h)

def Weights.good (W : Weights) (q x y u d : Int) : Bool :=
  decide (0 ≤ q*(W.a*x+W.b*u-W.L*d)+(N-q)*(W.a*y+W.h*u-W.J*d))

def vert (G : RangeI) (W V R : Weights) (q : Int) (p : Plane) : Bool :=
  let X := loss p.x p.d G.lo G.hi
  let Y := loss p.y p.d G.elo G.ehi
  let U := loss p.u p.d G.lo G.hi
  let D := N*p.d*p.d
  W.good q X Y U D && V.good q X Y U D && R.good q X Y U D

def triple (ps : List Plane) (test : Plane → Bool) (a b c : Plane) : Bool :=
  let p := meet a b c
  p.d == 0 || !(ps.all (contains p)) || test p

def check2 (f : Plane → Plane → Bool) : List Plane → Bool
  | [] => true
  | p :: ps => ps.all (f p) && check2 f ps

def check3 (f : Plane → Plane → Plane → Bool) : List Plane → Bool
  | [] => true
  | p :: ps => check2 (f p) ps && check3 f ps

def poly (ps : List Plane) (test : Plane → Bool) : Bool :=
  check3 (triple ps test) ps

structure Bin where
  stop : Int
  q : Int

def bins (G : RangeI) (A : Slope) (l h t : Int) (W V R : Weights) : Int → List Bin → Bool
  | u, [] => u == N
  | u, b::bs =>
    decide (u ≤ b.stop ∧ 0 < b.q ∧ b.q < N) &&
    poly (upper A l h t u b.stop) (vert G W V R b.q) &&
    poly (lower A h t u b.stop) (vert G W V R b.q) &&
    bins G A l h t W V R b.stop bs

structure Slice where
  stop : Int
  t : Int
  left : List Bin
  right : List Bin

def pair (G : RangeI) (A : Slope) (P : Patch) (m : MatrixI)
    (s t x y l h : Int) (bs : List Bin) : Bool :=
  let W := P.corner m s x
  let V := P.corner m s y
  let R := P.ray s
  W.pos && V.pos && R.pos && bins G A l h t W V R 0 bs

def slices (G : RangeI) (A : Slope) (P : Patch) (m : MatrixI) (endpt : Int) :
    Int → List Slice → Bool
  | x, [] => decide (endpt ≤ x)
  | x, b::bs => decide (x ≤ b.stop ∧ -N ≤ b.t ∧ b.t ≤ N) &&
    pair G A P m 1 b.t x b.stop G.neg G.pos b.left &&
    pair G A P m (-1) (-b.t) x b.stop (-G.pos) (-G.neg) b.right &&
    slices G A P m endpt b.stop bs

end MinPlus38.Cert

namespace MinPlus38.Cert

def RangeI.valid (g : RangeI) : Bool :=
  decide (0 < g.small ∧ 0 < g.eps ∧ 0 < g.lo ∧ g.lo ≤ g.hi ∧ 10*g.hi ≤ N ∧
    0 < g.elo ∧ g.elo ≤ g.ehi ∧ 3*g.ehi ≤ N ∧ -N ≤ g.neg ∧ g.pos ≤ N)

def Slope.valid (g : RangeI) (A : Slope) : Bool :=
  let L := 5*g.big-12*g.eps
  let T := 10*g.big-17*g.eps
  let Q := A.I*(6*N*N+A.σ*A.σ)
  decide (0 < A.I ∧ N ≤ A.H ∧ 0 < A.σ ∧ 0 < A.K ∧ 0 ≤ A.b ∧ 100*A.K ≤ 23*N ∧
    5*g.small < 2*L ∧ 5*g.small < T ∧
    A.I*A.I*T*T ≤ N*N*(T*T-25*g.small*g.small) ∧
    4*N*N*L*L ≤ A.H*A.H*(4*L*L-25*g.small*g.small) ∧
    A.K*31416*3*N*N*N ≤ 10000*A.σ*Q ∧
    947*(N+g.elo)*3*N*N*N*N ≤ 10000*g.elo*Q*A.b)

def Patch.dom (P : Patch) (u v : Int) : Bool :=
  decide ((P.b*v-u*N)*(P.b*v-u*N) ≤ (P.a-N)*(P.f*v*v-u*u*N))

def Patch.valid (P : Patch) : Bool :=
  decide (0 < P.D ∧ -N < P.c ∧ P.c < N ∧ 0 < P.l ∧ 0 < P.r ∧ 0 ≤ P.kl ∧ 0 ≤ P.kr ∧
    N < P.a ∧ 0 ≤ P.b*N+P.l*P.a ∧ P.b*N ≤ P.r*P.a) &&
    P.dom 0 1 && P.dom (-P.D) (N+P.c) && P.dom P.D (N-P.c)

structure Slab where
  ang : Slope
  lo : Int
  hi : Int
  body : List Slice

structure Region where
  g : RangeI
  p : Patch
  mid : Slab
  left : Slab
  right : Slab
  both : Slab

def Region.slab (r : Region) (i j : Bool) : Slab :=
  if i then (if j then r.both else r.left) else (if j then r.right else r.mid)

def Slab.bounds (s : Slab) (P : Patch) (i j : Bool) : Bool :=
  (decide (s.lo*(N+P.c) ≤ -P.D*N) || (!i && decide (s.lo ≤ -P.l)) || (j && decide (s.lo ≤ P.r))) &&
  (decide (P.D*N ≤ s.hi*(N-P.c)) || (i && decide (-P.l ≤ s.hi)) || (!j && decide (P.r ≤ s.hi)))

def Slab.basic (s : Slab) (G : RangeI) (P : Patch) (i j : Bool) : Bool :=
  let m := P.mat i j
  s.ang.valid G && decide (m.b*m.b < m.a*m.f) && s.bounds P i j

def Slab.pass (s : Slab) (G : RangeI) (P : Patch) (i j : Bool) : Bool :=
  s.basic G P i j && slices G s.ang P (P.mat i j) s.hi s.lo s.body

def Region.pass (r : Region) : Bool :=
  r.g.valid && r.p.valid &&
  r.mid.pass r.g r.p false false && r.left.pass r.g r.p true false &&
  r.right.pass r.g r.p false true && r.both.pass r.g r.p true true

end MinPlus38.Cert
