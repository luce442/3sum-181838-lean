/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKBoxF of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKFast
set_option maxHeartbeats 1800000

/-! # CapK (part 5): the fast box check (`NodeRec.boxOK`)

`kNum` is kept (it is cheap: one big-number evaluation per form). The digit scan `hullList`, its
position list `validPos`, `ratTick` and the row map `rowB` are replaced by bare-recursor versions over
`Zp`; `boxAtR` is `boxAt` with the row function abstracted. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-- The `validPos` test. -/
def kvpTest (d f : ℕ) : Bool := Nat.ble (Nat.add (Nat.div f (Nat.add d 1)) (Nat.mod f (Nat.add d 1))) d

/-- `kvpLoop d k acc`: the positions `< k` passing the test, ascending, followed by `acc`. -/
noncomputable def kvpLoop (d : ℕ) (k : ℕ) : List ℕ → List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun j ih acc => ih (bsel (kvpTest d j) (j :: acc) acc)) k

noncomputable def kValidPos (d : ℕ) : List ℕ := kvpLoop d (Nat.mul (Nat.add d 1) (Nat.add d 1)) []

/-- Normalize a pair (one side zero), so products cost one big multiplication. -/
def znorm (a : Zp) : Zp := ⟨Nat.sub a.p a.n, Nat.sub a.n a.p⟩

/-- `E.evalZ` over normalized `Zp`, with the bare recursor. -/
noncomputable def kevalZ (σ : ℕ → Zp) (e : Ck.E) : Zp :=
  @Ck.E.rec (fun _ => Zp) (fun i => σ i) (fun c => encZ c)
    (fun _ _ x y => znorm (zadd x y)) (fun _ _ x y => znorm (zsub x y))
    (fun _ _ x y => znorm (zmul x y)) e

/-- `Cone3.kpt` as a natural pair. -/
def kkpt (C : Cone3) (K d : ℕ) (k : ℕ) : Zp :=
  ⟨C.v0.get k * K ^ (d + 1) + C.v1.get k * K + C.v2.get k, 0⟩

/-- `kNum` with the fast evaluator. -/
noncomputable def kNumF (f : FT) (d : ℕ) (C : Cone3) : ℕ × ℕ :=
  let W := klog2 (f.2 * C.maxCol ^ d) + 2
  let K := 2 ^ W
  let bias : ℕ := 2 ^ (W - 1) * ((K ^ ((d + 1) * (d + 1)) - 1) / (K - 1))
  (W, ztoNat (zadd (kevalZ (kkpt C K d) f.1) ⟨bias, 0⟩))

/-- `ratTick` over `Zp`. -/
noncomputable def kratTick (hx hy x y : ℕ) : Zp × Zp :=
  bsel (Nat.ble hx x)
    ((⟨Nat.div (Nat.mul 100000000000000 (Nat.sub x hx)) (Nat.sub y hy), 0⟩ : Zp),
     (⟨Nat.div (Nat.add (Nat.mul 100000000000000 (Nat.sub x hx)) (Nat.sub (Nat.sub y hy) 1))
        (Nat.sub y hy), 0⟩ : Zp))
    ((⟨0, Nat.div (Nat.add (Nat.mul 100000000000000 (Nat.sub hx x)) (Nat.sub (Nat.sub y hy) 1))
        (Nat.sub y hy)⟩ : Zp),
     (⟨0, Nat.div (Nat.mul 100000000000000 (Nat.sub hx x)) (Nat.sub y hy)⟩ : Zp))

/-- The hull scan as a strict left fold: the accumulator is always a constructor pair (the
comparisons are in control flow, not in lazy `zmin`/`zmax` thunks). -/
noncomputable def khullS (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) :
    Option (Zp × Zp) → Option (Zp × Zp) :=
  @List.rec ℕ (fun _ => Option (Zp × Zp) → Option (Zp × Zp)) (fun acc => acc)
    (fun f _ ih acc =>
      bsel (Nat.blt hd (digit Wd md Md f))
        (@Option.rec (Zp × Zp) (fun _ => Option (Zp × Zp))
          (ih (some (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f))))
          (fun q => bsel (zle (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).1 q.1)
            (bsel (zle q.2 (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2)
              (ih (some (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f))))
              (ih (some ((kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).1, q.2))))
            (bsel (zle q.2 (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2)
              (ih (some (q.1, (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2)))
              (ih (some q)))) acc)
        none) l

/-- `hullList` (pairs; `none` on an empty list or a nonpositive denominator digit). -/
noncomputable def khull (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) : Option (Zp × Zp) :=
  khullS Wn Wd mn md hn hd Mn Md l none

noncomputable def kratioHull (num den : FT) (d : ℕ) (C : Cone3) : Option IvP :=
  @Option.rec (Zp × Zp) (fun _ => Option IvP) none (fun q => some ⟨q.1, q.2⟩)
    (khull (kNumF num d C).1 (kNumF den d C).1 (2 ^ (kNumF num d C).1 - 1)
      (2 ^ (kNumF den d C).1 - 1) (2 ^ ((kNumF num d C).1 - 1)) (2 ^ ((kNumF den d C).1 - 1))
      (kNumF num d C).2 (kNumF den d C).2 (kValidPos d))

/-- `List.mapM` for `Option` with bare recursors. -/
noncomputable def kmapM {α β : Type} (f : α → Option β) (l : List α) : Option (List β) :=
  @List.rec α (fun _ => Option (List β)) (some [])
    (fun a _ ih => @Option.rec β (fun _ => Option (List β)) none
      (fun b => @Option.rec (List β) (fun _ => Option (List β)) none (fun bs => some (b :: bs)) ih)
      (f a)) l

noncomputable def krowB (C : Cone3) (g : ℕ × List FT) : Option (List IvP) :=
  @List.rec FT (fun _ => Option (List IvP)) none
    (fun den vals _ => kmapM (fun v => kratioHull v den g.1 C) vals) g.2

/-- The body of `boxAt` on its eight rows. -/
def boxBody (r0 r1 r2 r3 r4 r5 r6 r7 : Option (List SrIval)) : Option Box :=
    match r0, r1, r2, r3, r4, r5, r6, r7 with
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

/-- `boxAt` with the row function abstracted (`boxAtR rowB = boxAt` by `rfl`). -/
def boxAtR (rb : Cone3 → ℕ × List FT → Option (List SrIval)) (gs : List (ℕ × List FT))
    (C : Cone3) : Option Box :=
  match gs with
  | [g0, g1, g2, g3, g4, g5, g6, g7] =>
    boxBody (rb C g0) (rb C g1) (rb C g2) (rb C g3) (rb C g4) (rb C g5) (rb C g6) (rb C g7)
  | _ => none

theorem boxAtR_rowB : boxAtR rowB = boxAt := rfl

/-- `boxBody` over `IvP`. -/
noncomputable def kboxBody (r0 r1 r2 r3 r4 r5 r6 r7 : Option (List IvP)) : Option BoxP :=
    match r0, r1, r2, r3, r4, r5, r6, r7 with
    | some [sl], some [B0, B1, B2], some [s0, S, s2, e, t0, t1, t2, X],
      some [h0, h1, h2, p0, p1], some [L], some [h], some [u], some [a] =>
      bsel (band (band (band (band (band (band (band (band (band (band
          (zpos (zneg sl.lo)) (zpos e.lo)) (zpos L.lo)) (zpos h.lo))
          (zpos (isub u (imul (isq a) h)).lo)) (zpos B0.lo)) (zpos B1.lo)) (zpos B2.lo))
          (zeq S.lo kT)) (zeq S.hi kT)) (zlt e.hi (zmin s0.lo (zmin S.lo s2.lo))))
        (some ⟨ipt (zneg sl.lo), B0, B1, B2, s0, S, s2, t0, t1, t2, e, X, h,
          isub u (imul (isq a) h), h0, h1, h2, isub p0 (imul a h0), isub p1 (imul a h1),
          isub (ineg p0) (imul a h2), L⟩) none
    | _, _, _, _, _, _, _, _ => none

noncomputable def kboxAt (gs : List (ℕ × List FT)) (C : Cone3) : Option BoxP :=
  match gs with
  | [g0, g1, g2, g3, g4, g5, g6, g7] =>
    kboxBody (krowB C g0) (krowB C g1) (krowB C g2) (krowB C g3) (krowB C g4) (krowB C g5)
      (krowB C g6) (krowB C g7)
  | _ => none

/-- Field-wise comparison of a fast box with a box. -/
noncomputable def kivEq (I : IvP) (J : SrIval) : Bool := band (zeq I.lo (encZ J.lo)) (zeq I.hi (encZ J.hi))

noncomputable def kboxEq (B : BoxP) (X : Box) : Bool :=
  band (band (band (band (band (band (band (band (band (band (band (band (band (band (band (band
    (band (band (band (band (kivEq B.C X.C) (kivEq B.B0 X.B0)) (kivEq B.B1 X.B1)) (kivEq B.B2 X.B2))
    (kivEq B.s0 X.s0)) (kivEq B.s1 X.s1)) (kivEq B.s2 X.s2)) (kivEq B.t0 X.t0)) (kivEq B.t1 X.t1))
    (kivEq B.t2 X.t2)) (kivEq B.e X.e)) (kivEq B.X X.X)) (kivEq B.h X.h)) (kivEq B.R X.R))
    (kivEq B.hd0 X.hd0)) (kivEq B.hd1 X.hd1)) (kivEq B.hd2 X.hd2)) (kivEq B.pd0 X.pd0))
    (kivEq B.pd1 X.pd1)) (kivEq B.pd2 X.pd2)) (kivEq B.L X.L)

noncomputable def NodeRec.boxOKH (gs : List (ℕ × List FT)) (r : NodeRec) : Bool :=
  @Option.rec BoxP (fun _ => Bool) false (fun B => kboxEq B r.box) (kboxAt gs r.cone)

noncomputable def NodeRec.boxOKG (gs : List (ℕ × List FT)) (r : NodeRec) : Bool :=
  (kboxAt gs r.cone).map BoxP.dec == some r.box

noncomputable def krowD (C : Cone3) (g : ℕ × List FT) : Option (List SrIval) :=
  (krowB C g).map (List.map IvP.dec)

noncomputable def NodeRec.boxOKF (gs : List (ℕ × List FT)) (r : NodeRec) : Bool :=
  boxAtR krowD gs r.cone == some r.box

end APSPResearch.Modular.Sr2Cap.CapK
