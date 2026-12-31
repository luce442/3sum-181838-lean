/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKZ of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapCheck
set_option maxHeartbeats 1800000

/-! # CapK (part 1): kernel-friendly signed integers and intervals

A signed integer is a pair of naturals `⟨p, n⟩` denoting `p - n` (`Zp.dec`). Every operation is
built from the GMP-accelerated kernel primitives `Nat.add/sub/mul/div/ble/blt/beq` and bare
recursors (`Bool.rec`, `Option.rec`, `List.rec`), so `decide +kernel` evaluates them without
the instance chains and `Int` constructor matches of the reference checker. Every operation is
exact: `Zp.dec` commutes with all of them, with no range conditions. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-- `cond` as a bare recursor (one iota step in the kernel). -/
noncomputable def bsel {α : Sort _} (c : Bool) (t e : α) : α := @Bool.rec (fun _ => α) e t c
/-- `&&` as a bare recursor. -/
noncomputable def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
/-- `||` as a bare recursor. -/
noncomputable def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
/-- `Option.bind` as a bare recursor. -/
noncomputable def obind {α β : Type} (o : Option α) (k : α → Option β) : Option β :=
  @Option.rec α (fun _ => Option β) none k o
/-- `match o with | some a => k a | none => false` as a bare recursor. -/
noncomputable def oall {α : Type} (o : Option α) (k : α → Bool) : Bool :=
  @Option.rec α (fun _ => Bool) false k o

structure Zp where
  p : ℕ
  n : ℕ

def Zp.dec (a : Zp) : ℤ := (a.p : ℤ) - (a.n : ℤ)

/-- The encoding of an integer (used once per input value). -/
def encZ (z : ℤ) : Zp := ⟨z.toNat, (-z).toNat⟩

def z0 : Zp := ⟨0, 0⟩
def zadd (a b : Zp) : Zp := ⟨Nat.add a.p b.p, Nat.add a.n b.n⟩
def zsub (a b : Zp) : Zp := ⟨Nat.add a.p b.n, Nat.add a.n b.p⟩
def zneg (a : Zp) : Zp := ⟨a.n, a.p⟩
def zmul (a b : Zp) : Zp :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n), Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
/-- `k · a` for a natural `k`. -/
def zmulN (k : ℕ) (a : Zp) : Zp := ⟨Nat.mul k a.p, Nat.mul k a.n⟩
def zle (a b : Zp) : Bool := Nat.ble (Nat.add a.p b.n) (Nat.add b.p a.n)
def zlt (a b : Zp) : Bool := Nat.blt (Nat.add a.p b.n) (Nat.add b.p a.n)
def zeq (a b : Zp) : Bool := Nat.beq (Nat.add a.p b.n) (Nat.add b.p a.n)
/-- `0 ≤ a` -/
def znn (a : Zp) : Bool := Nat.ble a.n a.p
/-- `0 < a` -/
def zpos (a : Zp) : Bool := Nat.blt a.n a.p
noncomputable def zmin (a b : Zp) : Zp := bsel (zle a b) a b
noncomputable def zmax (a b : Zp) : Zp := bsel (zle a b) b a
/-- `a / m` (`Int.ediv`, i.e. floor division) by a natural `m`. -/
noncomputable def zfdivN (a : Zp) (m : ℕ) : Zp :=
  bsel (Nat.ble a.n a.p) ⟨Nat.div (Nat.sub a.p a.n) m, 0⟩
    ⟨0, Nat.div (Nat.add (Nat.sub a.n a.p) (Nat.sub m 1)) m⟩
/-- `-((-a) / m)` (`srCeilDiv` by a natural). -/
noncomputable def zcdivN (a : Zp) (m : ℕ) : Zp :=
  bsel (Nat.ble a.p a.n) ⟨0, Nat.div (Nat.sub a.n a.p) m⟩
    ⟨Nat.div (Nat.add (Nat.sub a.p a.n) (Nat.sub m 1)) m, 0⟩
/-- `Int.ediv a b` for any `b`. -/
noncomputable def zediv (a b : Zp) : Zp :=
  bsel (Nat.ble b.p b.n) (zneg (zfdivN a (Nat.sub b.n b.p))) (zfdivN a (Nat.sub b.p b.n))
/-- `-((-a) / b)` for any `b`. -/
noncomputable def zcdiv (a b : Zp) : Zp := zneg (zediv (zneg a) b)
/-- `a.toNat` -/
def ztoNat (a : Zp) : ℕ := Nat.sub a.p a.n

/-! ## Intervals -/

structure IvP where
  lo : Zp
  hi : Zp

def IvP.dec (I : IvP) : SrIval := ⟨I.lo.dec, I.hi.dec⟩
def encI (I : SrIval) : IvP := ⟨encZ I.lo, encZ I.hi⟩

def ipt (x : Zp) : IvP := ⟨x, x⟩
/-- `ofI k` for a natural `k`. -/
def iofN (k : ℕ) : IvP := ⟨⟨Nat.mul k 100000000000000, 0⟩, ⟨Nat.mul k 100000000000000, 0⟩⟩
/-- `ofQ a b`. -/
noncomputable def iofQ (a b : Zp) : IvP :=
  ⟨zediv (zmulN 100000000000000 a) b, zcdiv (zmulN 100000000000000 a) b⟩
/-- `ofQ a b` for a natural `b`. -/
noncomputable def iofQN (a : Zp) (b : ℕ) : IvP :=
  ⟨zfdivN (zmulN 100000000000000 a) b, zcdivN (zmulN 100000000000000 a) b⟩
def iaddI (I : IvP) (n : Zp) : IvP :=
  ⟨zadd I.lo (zmulN 100000000000000 n), zadd I.hi (zmulN 100000000000000 n)⟩
def isubI (n : Zp) (I : IvP) : IvP :=
  ⟨zsub (zmulN 100000000000000 n) I.hi, zsub (zmulN 100000000000000 n) I.lo⟩
noncomputable def idivN (I : IvP) (b : ℕ) : IvP := ⟨zfdivN I.lo b, zcdivN I.hi b⟩
def ineg (I : IvP) : IvP := ⟨zneg I.hi, zneg I.lo⟩
def iadd (I J : IvP) : IvP := ⟨zadd I.lo J.lo, zadd I.hi J.hi⟩
def isub (I J : IvP) : IvP := ⟨zsub I.lo J.hi, zsub I.hi J.lo⟩
def ilower (I : IvP) : IvP := ⟨I.lo, I.lo⟩
def iupper (I : IvP) : IvP := ⟨I.hi, I.hi⟩
noncomputable def imulInt (n : Zp) (I : IvP) : IvP :=
  bsel (znn n) ⟨zmul n I.lo, zmul n I.hi⟩ ⟨zmul n I.hi, zmul n I.lo⟩
/-- the general branch of `mul` -/
noncomputable def imulG (I J : IvP) : IvP :=
  ⟨zfdivN (zmin (zmin (zmul I.lo J.lo) (zmul I.lo J.hi)) (zmin (zmul I.hi J.lo) (zmul I.hi J.hi)))
      100000000000000,
   zcdivN (zmax (zmax (zmul I.lo J.lo) (zmul I.lo J.hi)) (zmax (zmul I.hi J.lo) (zmul I.hi J.hi)))
      100000000000000⟩
noncomputable def imul (I J : IvP) : IvP :=
  bsel (band (znn I.lo) (znn J.lo))
    ⟨zfdivN (zmul I.lo J.lo) 100000000000000, zcdivN (zmul I.hi J.hi) 100000000000000⟩
    (imulG I J)
noncomputable def isq (I : IvP) : IvP :=
  bsel (znn I.lo) (imul I I)
    (bsel (zlt I.hi z0) (imul (ineg I) (ineg I))
      ⟨z0, zcdivN (zmul (zmax (zneg I.lo) I.hi) (zmax (zneg I.lo) I.hi)) 100000000000000⟩)
noncomputable def idiv (I J : IvP) : Option IvP :=
  bsel (zpos J.lo)
    (some ⟨zediv (zmulN 100000000000000 I.lo) (bsel (znn I.lo) J.hi J.lo),
      zcdiv (zmulN 100000000000000 I.hi) (bsel (znn I.hi) J.lo J.hi)⟩)
    none
/-- Binary-search guess for `Nat.log2 n` (exact below `2 ^ 4096`; only a guess, checked by `klog2`). -/
noncomputable def klog2g (n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
    (fun b ih lo => ih (bsel (Nat.ble (Nat.pow 2 (Nat.add lo (Nat.pow 2 b))) n)
      (Nat.add lo (Nat.pow 2 b)) lo)) 12 0

/-- `Nat.log2` (which the kernel evaluates bit by bit) via a checked guess. -/
noncomputable def klog2 (n : ℕ) : ℕ :=
  bsel (band (Nat.ble (Nat.pow 2 (klog2g n)) n) (Nat.blt n (Nat.pow 2 (Nat.add (klog2g n) 1))))
    (klog2g n) (Nat.log2 n)

/-- Newton guess for `Nat.sqrt n` from above (only a guess, checked by `ksqrt`). -/
noncomputable def ksqrtg (n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun g => g)
    (fun _ ih g => ih (bsel (Nat.blt (Nat.div (Nat.add g (Nat.div n g)) 2) g)
      (Nat.div (Nat.add g (Nat.div n g)) 2) g)) 10
    (Nat.pow 2 (Nat.add (Nat.div (klog2 n) 2) 1))

/-- `Nat.sqrt` (well-founded Newton iteration in the kernel) via a checked guess. -/
noncomputable def ksqrt (n : ℕ) : ℕ :=
  bsel (band (Nat.ble (Nat.mul (ksqrtg n) (ksqrtg n)) n)
      (Nat.blt n (Nat.mul (Nat.add (ksqrtg n) 1) (Nat.add (ksqrtg n) 1))))
    (ksqrtg n) (Nat.sqrt n)

noncomputable def isqrt (I : IvP) : Option IvP :=
  bsel (band (znn I.lo) (zle I.lo I.hi))
    (some ⟨⟨ksqrt (Nat.mul (ztoNat I.lo) 100000000000000), 0⟩,
      ⟨Nat.add (ksqrt (Nat.mul (ztoNat I.hi) 100000000000000)) 1, 0⟩⟩)
    none
noncomputable def ifoldMaxHi (l : List IvP) : Zp → Zp :=
  @List.rec IvP (fun _ => Zp → Zp) (fun m => m) (fun I _ ih m => ih (zmax m I.hi)) l
noncomputable def ifoldMinLo (l : List IvP) : Zp → Zp :=
  @List.rec IvP (fun _ => Zp → Zp) (fun m => m) (fun I _ ih m => ih (zmin m I.lo)) l
/-- `posMaxL` -/
noncomputable def iposMaxL (l : List IvP) : IvP := ipt (ifoldMaxHi l z0)
/-- `minLo` -/
noncomputable def iminLo (a : IvP) (l : List IvP) : IvP := ipt (ifoldMinLo l a.lo)
noncomputable def ipiHi : IvP := iofQN ⟨22, 0⟩ 7
noncomputable def icutI : IvP := iofQN ⟨724, 0⟩ 1000
noncomputable def iinv (y : IvP) : Option IvP := idiv (iofN 1) y

end APSPResearch.Modular.Sr2Cap.CapK
