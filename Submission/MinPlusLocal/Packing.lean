/- Integer-only verification of a projective cone cover. The packed value
tracks a bound on the sum of absolute values of the coefficients. -/
import Submission.MinPlusLocal.DataRegion
set_option autoImplicit false
namespace MinPlus38.Cert

structure Triple (α : Type) where
  x : α
  y : α
  z : α

abbrev Ray := Triple Nat
abbrev Cell := Triple Ray

def Ray.plus (a b : Ray) (p q : Nat) : Ray :=
  ⟨p*a.x+q*b.x,p*a.y+q*b.y,p*a.z+q*b.z⟩

def Cell.rot (v : Cell) (j : Nat) : Cell :=
  if j == 0 then v else if j == 1 then ⟨v.y,v.z,v.x⟩ else ⟨v.z,v.x,v.y⟩

def Cell.fst (v : Cell) (p q : Nat) : Cell := ⟨v.x,v.x.plus v.y p q,v.z⟩
def Cell.snd (v : Cell) (p q : Nat) : Cell := ⟨v.x.plus v.y p q,v.y,v.z⟩

def Cell.initial : Cell := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

structure Code where
  val : Int
  size : Nat

namespace Code
def add (a b : Code) : Code := ⟨a.val+b.val,a.size+b.size⟩
def sub (a b : Code) : Code := ⟨a.val-b.val,a.size+b.size⟩
def mul (a b : Code) : Code := ⟨a.val*b.val,a.size*b.size⟩
def scale (v : Int) (a : Code) : Code := ⟨v*a.val,v.natAbs*a.size⟩
def sq (a : Code) : Code := mul a a
instance : Add Code := ⟨add⟩
instance : Sub Code := ⟨sub⟩
instance : Mul Code := ⟨mul⟩

def linear (W d a b c : Nat) : Code :=
  ⟨Int.ofNat (a * 2 ^ ((d+1)*W) + b * 2 ^ W + c),a+b+c⟩

def pack (W d : Nat) (z : Cell) : Triple Code :=
  ⟨linear W d z.x.x z.y.x z.z.x,linear W d z.x.y z.y.y z.z.y,linear W d z.x.z z.y.z z.z.z⟩

def bias (W d : Nat) : Nat :=
  2^(W-1)*((2^(W*((d+1)*(d+1)))-1)/(2^W-1))

def ok (W d : Nat) (a : Code) : Bool :=
  let b := bias W d
  decide (a.size < 2^(W-1)) && (((a.val + (b:Int)).toNat &&& b) == b)
end Code

structure Form where
  den : Code
  E : Code
  S : Triple Code
  T : Triple Code

def forms (v : Triple Code) : Form :=
  let Z := v.x+v.y+v.z
  let D := (v.x+v.y)*(v.y+v.z)*(v.z+v.x)
  let e := Code.scale 2 (v.x*v.y*v.z)
  let f := fun j : Code => Z*j*(Z-j)
  let a := f v.x
  let b := f v.y
  let c := f v.z
  ⟨D,e,⟨a,b,c⟩,⟨Code.scale 2 a-e, Code.scale 2 b-e, Code.scale 2 c-e⟩⟩

structure Offer where
  g : Nat
  m : Triple Int
  credit : Int
  single : Bool

def tariff (s : Form) : Code :=
  Code.scale 1613451594034 s.den - Code.scale 266792479290 s.S.y -
    Code.scale 204204984554 s.S.z

def bill (o : Offer) (s : Form) : Code :=
  let x := Code.scale o.m.x s.T.x
  let y := Code.scale o.m.y s.T.y
  let z := Code.scale o.m.z s.T.z
  let p := Code.scale (693330812474*693330812474) (y*z) +
    Code.scale (1403233666666*1403233666666) (x*z) +
    Code.scale (897535797026*897535797026) (x*y)
  let v := Code.scale 4 (s.S.x.sq*y*z+s.S.y.sq*x*z+s.S.z.sq*x*y) -
    Code.scale o.credit (s.E*s.T.x*s.T.y*s.T.z)
  Code.scale 4 ((tariff s).sq*(x+y+z)*x*y*z)-p*v

def fits (W : Nat) (g : RangeI) (s : Form) : Bool :=
  let ok := Code.ok W 3
  let e := Code.scale N s.E
  let delta := Code.scale N (s.S.x - s.S.z)
  ok (Code.scale g.eps s.den-e) && ok (Code.scale g.small s.den-Code.scale N s.S.y) &&
  ok (Code.scale N s.S.x-Code.scale g.big s.den) && ok (Code.scale N s.S.z-Code.scale g.big s.den) &&
  ok (e-Code.scale g.lo s.T.x) && ok (Code.scale g.hi s.T.x-e) &&
  ok (e-Code.scale g.lo s.T.z) && ok (Code.scale g.hi s.T.z-e) &&
  ok (e-Code.scale g.elo s.T.y) && ok (Code.scale g.ehi s.T.y-e) &&
  ok (delta-Code.scale g.neg s.E) && ok (Code.scale g.pos s.E-delta)

def quadI (m : MatrixI) (a b c d : Code) : Code :=
  Code.scale m.a (a*c) + Code.scale m.b (a*d+b*c) + Code.scale m.f (b*d)

def axes (P : Patch) (m : MatrixI) (σ : Int) (v : Form) : Triple Code :=
  let x := v.T.x
  let y := v.T.y
  let z := v.T.z
  let l := Code.scale (N+P.D) x + Code.scale N y
  let r := Code.scale (N+P.D) z + Code.scale N y
  let a := Code.scale P.c x - Code.scale N y
  let b := Code.scale P.c z + Code.scale N y
  let H := v.E*x*z
  let F := Code.scale M y
  let t := Code.scale (σ*σ) v.S.y.sq
  let j := F*x*x*(Code.scale (4*N*N) v.S.z.sq-t) - H*quadI m l a l a
  let k := F*z*z*(Code.scale (4*N*N) v.S.x.sq-t) - H*quadI m r b r b
  let u := F*x*z*(Code.scale (2*N*N) (v.S.x.sq+v.S.z.sq-(v.S.y-v.E).sq)+t) -
    H*quadI m l a r b
  ⟨j,k,u⟩

def turns (W : Nat) (R : Region) (i j : Bool) (v : Form) : Bool :=
  let u := axes R.p (R.p.mat i j) (R.slab i j).ang.σ v
  Code.ok W 30 (u.x*u.y-u.z.sq) && Code.ok W 30 (u.x) &&
    Code.ok W 30 (u.y)

end MinPlus38.Cert

namespace MinPlus38.Cert
def offer : Nat → Offer
  | 0 => ⟨0,⟨100,207,134⟩,52871,true⟩
  | 1 => ⟨0,⟨100000,183300,134000⟩,53496696965,true⟩
  | 2 => ⟨1,⟨100000,183600,134000⟩,53491295954,true⟩
  | 3 => ⟨2,⟨100000,184000,133900⟩,53442623224,true⟩
  | 4 => ⟨3,⟨100000,184700,134000⟩,53478531908,true⟩
  | 5 => ⟨4,⟨100000,185900,133900⟩,53417437918,true⟩
  | 6 => ⟨5,⟨100000,187900,133700⟩,53291587862,true⟩
  | 7 => ⟨6,⟨100000,192700,133500⟩,53116266647,true⟩
  | 8 => ⟨4,⟨100000,193900,144350⟩,57514504959,true⟩
  | 9 => ⟨5,⟨100000,198410,147470⟩,58665294751,true⟩
  | 10 => ⟨3,⟨100000,190640,141740⟩,56522472754,true⟩
  | 11 => ⟨2,⟨100000,188660,140040⟩,55855480653,true⟩
  | 12 => ⟨3,⟨100000,179350,127310⟩,50826121738,true⟩
  | 13 => ⟨4,⟨100000,177790,123810⟩,49418161168,true⟩
  | 14 => ⟨13,⟨100000,179830,130600⟩,52151639868,true⟩
  | 15 => ⟨14,⟨100000,182099,134618⟩,53740798644,false⟩
  | 16 => ⟨15,⟨100000,182778,135346⟩,54025625302,false⟩
  | 17 => ⟨16,⟨100000,183676,136190⟩,54356297525,false⟩
  | 18 => ⟨17,⟨100000,181191,133573⟩,53327515838,false⟩
  | 19 => ⟨18,⟨100000,179895,131963⟩,52692565346,false⟩
  | 20 => ⟨19,⟨100000,185038,137376⟩,54822232015,false⟩
  | 21 => ⟨20,⟨100000,186661,138829⟩,55392361639,false⟩
  | _ => ⟨0,⟨100,207,134⟩,52871,true⟩


def Offer.valid (o : Offer) (base : Bool) : Bool :=
  let m := o.m
  let P := (region o.g).p
  let K := (m.x+m.y+m.z)*(m.x+m.y+m.z)-2*(m.x*m.x+m.y*m.y+m.z*m.z)
  let B := m.x+m.z-m.y
  let X := N*B-P.D*m.y
  let Y := N*(m.z-m.x)-P.c*m.y
  let R := P.a*X+P.b*Y
  let S := P.b*X+P.f*Y
  let H := P.mat (decide (N*S+P.l*R ≤ 0)) (decide (P.r*R ≤ N*S))
  decide (0 < m.x ∧ 0 < m.y ∧ 0 < m.z) &&
    if base then decide (o.credit ≤ K) else
      decide (H.a*X*X+2*H.b*X*Y+H.f*Y*Y ≤ (K+B*B-o.credit)*M*N*N) &&
      (!o.single ||
       decide (P.kl = 0 ∧ P.kr = 0 ∧
        (region o.g).left.ang.σ = (region o.g).mid.ang.σ ∧
        (region o.g).right.ang.σ = (region o.g).mid.ang.σ ∧
        (region o.g).both.ang.σ = (region o.g).mid.ang.σ))

def w3 (h : Nat) := 72+3*h
def w18 (h : Nat) := 268+18*h
def w30 (h : Nat) := 644+30*h

def leaf (z : Cell) (a h : Nat) : Bool :=
  let o := offer a
  let R := region o.g
  let v := forms (Code.pack (w30 h) 30 z)
  o.valid (a == 0) && Code.ok (w18 h) 18 (bill o (forms (Code.pack (w18 h) 18 z))) &&
    (a == 0 || (fits (w3 h) R.g (forms (Code.pack (w3 h) 3 z)) &&
      turns (w30 h) R false false v &&
      (o.single || (turns (w30 h) R true false v && turns (w30 h) R false true v &&
        turns (w30 h) R true true v))))

inductive Plan where
  | tip (a h : Nat)
  | cut (j p q : Nat) (l r : Plan)

def walk (z : Cell) : Plan → Bool
  | .tip a h => leaf z a h
  | .cut j p q l r =>
    let t := z.rot j
    decide (0 < p ∧ 0 < q) && walk (t.fst p q) l && walk (t.snd p q) r
end MinPlus38.Cert
