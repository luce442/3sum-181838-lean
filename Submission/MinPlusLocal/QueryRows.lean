/-
  Per-target access to the selected-entry construction.
  SPDX-License-Identifier: Apache-2.0

  Adapted from Tao He's Bridge.finish and PaDetect.total_pos
  (Copyright 2026 Tao He, Apache-2.0) and the Joint.Final.many interface
  in josephbebel/3sum-egret-transfer at dbba2b556222d784632faf652b020c89a65c78e5.
  Changes: keep the whole vector of inner sums, prove correctness for a
  specified target, and compose this with the many-channel environment.
  See the accompanying README and license.
-/
import Submission.Joint.FinalBridge
import Submission.Offset.PaDetect

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
open Finset
namespace Boost.Offset.OutputRows

variable {p a b w c B : ℕ} [NeZero p]

def row {n d x : ℕ} (T : Trial n d) (post : Request p n x → ℤ) (k : Fin n) : ℤ :=
  ∑ z : Fin x → ZMod p, if k ∈ T.Us then post (k,z) else 0

/-- Positivity in an individual row is the desired all-target predicate. -/
theorem row_pos {n d j s u : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d)
    (G : Rows p j d) (k : Fin n) (ok : T.Sound) :
    0 < row T (PaDetect.post T H G) k ↔
      k ∈ T.Us ∧ ∃ i ∈ T.Ls, ∃ j ∈ T.Rs, T.l i + T.r j = T.u k := by
  constructor
  · intro pos
    have active : k ∈ T.Us := by
      by_contra bad
      simp [row,bad] at pos
    refine ⟨active,?_⟩
    by_contra missing
    have none (z : Fin (u*s) → ZMod p) : PaDetect.post T H G (k,z) = 0 := by
      apply if_neg
      intro h
      obtain ⟨r, hr, hit⟩ := mem_image.mp h
      have hpair := mem_records.mp hr
      exact missing ⟨r.1,hpair.1,r.2,hpair.2.1,hit⟩
    simp [row,active,none] at pos
  · rintro ⟨hk, i, hi, j, hj, eqn⟩
    let z := pref (w := w) (u := u) (s := s) (hash H (T.L i))
    have hpair : (i,j) ∈ records T H G (k,z) := by
      refine mem_records.mpr ⟨hi,hj,rfl,?_,?_⟩
      · exact (hash_add H _ _).symm.trans (congrArg (hash H) (ok i hi j hj k hk eqn))
      · exact (hash_add G _ _).symm.trans (congrArg (hash G) (ok i hi j hj k hk eqn))
    have hvalue : T.u k ∈ support T H G (k,z) := mem_image.mpr ⟨(i,j),hpair,eqn⟩
    unfold row
    apply sum_pos'
    · intro zz _
      simp only [if_pos hk, PaDetect.post]
      split <;> norm_num
    · exact ⟨z,mem_univ _,by simp [hk, PaDetect.post, hvalue]⟩

variable {I : Type} {n d s j t : I → ℕ} {e env : I → Val}
    {T : ∀ i, Trial (n i) (d i)}

/-- Replace the outer scalar reduction by a table. Each group is read once. -/
theorem keep_rows (F : ∀ i, Request p (n i) ((a+b)*s i) → Val)
    (post : ∀ i, Request p (n i) ((a+b)*s i) → ℤ)
    (he : Fast n env e) (hr : Bridge.Readable n env (T := T) F)
    (ht : Ready n d e T) (hs : Short n s) (fs : FastN n e s)
    (hc : ∀ i, n i * p ^ ((a+b)*s i) ≤ t i)
    (hp : FastZ (n ∘ Sigma.fst) (fun z : ReqIdx p (fun i => (a+b)*s i) T =>
      .pair (ext e n ⟨z.1,z.2.val.1⟩) (F z.1 z.2.val)) (fun z => post z.1 z.2.val)) :
    Can n env t (fun i => .tab fun k => .num (row (T i) (post i) k)) := by
  let x i := (a+b)*s i
  let m i := Fintype.card (ZMod p) ^ x i
  have sx : Short n x := hs.mul _
  have fx : FastN n env x := (FastN.const _).mul (Fast.comp he fs)
  have pm : Poly n m := sx.pow _
  have fm : FastN n env m := (FastN.const _).pow fx sx.slow
  have mp : ∀ i, 0 < m i := fun i => Nat.pow_pos (by rw [ZMod.card]; exact NeZero.pos p)
  let val (i : I) (r : Fin (n i)) (k : Fin (m i)) :=
    if r ∈ (T i).Us then post i (r,Radix.all (x i) k) else 0
  let v := (Sigma.fst : Idx n → I)
  let l := m ∘ v
  let w' := (Sigma.fst : Idx l → Idx n)
  let initial := ext (ext env n) l
  have orig : Fast (n ∘ v) (ext env n) (ext e n) := Fast.pair (Fast.extend he n) FastN.idx
  have mask : FastP (n ∘ v ∘ w') initial (fun z => z.1.2 ∈ (T z.1.1).Us) :=
    Fast.extend (Fast.comp orig ht.target.mask) l
  have hval : FastZ (n ∘ v ∘ w') initial (fun z => val z.1.1 z.1.2 z.2) := by
    apply Can.cond mask
    · let J := {z : Idx l // z.1.2 ∈ (T z.1.1).Us}
      let u := fun z : J => z.val.1.1
      let aux := fun z : J => initial z.val
      let q : ∀ z : J, Request p (n (u z)) (x (u z)) := fun z =>
        (z.val.1.2, Radix.all (x (u z)) z.val.2)
      let idx : J → ReqIdx p x T := fun z => ⟨u z,⟨q z,mem_requests.mpr z.property⟩⟩
      have base : Fast (n ∘ u) aux (env ∘ u) := Fast.fst (Can.fst _ _)
      have fi : FastN (n ∘ u) aux (fun z => (q z).1.val) := Fast.snd (Can.fst _ _)
      have fv : FastV (n ∘ u) aux (fun z => (q z).2) := Radix.all_fast (sx.comp u)
        (Tensor.pullFast u base fx) (k := fun z => z.val.2) (Can.snd _ _)
      have fa := hr u q base fi fv (fun z => z.property)
      have feed := Fast.pair (Fast.pair (Tensor.pullFast u base he) fi) fa
      apply (Fast.comp feed (Fast.pull hp idx)).congr
      intro z
      change Val.num (post (u z) (q z)) = _
      simp only [val,if_pos z.property,q,u]
    · apply (Can.const 0).congr
      intro z
      simp only [val,if_neg z.property]
  have inner : Can (n ∘ v) (ext env n) l (fun z => .num (∑ k, val z.1 z.2 k)) :=
    Can.sum (pm.comp v) (Fast.extend fm n) (fun z => val z.1 z.2) hval
  have rows := (Can.tabBound (Poly.self n) Can.size
    (fun i k => Val.num (∑ r, val i k r)) mp inner).le (s := t) fun i => by
      simpa only [m,x,ZMod.card] using hc i
  apply rows.congr
  intro i
  apply congrArg Val.tab
  funext k
  apply congrArg Val.num
  exact (Radix.all (A := ZMod p) (x i)).sum_comp
    (fun z => if k ∈ (T i).Us then post i (k,z) else 0)

open Joint in
/-- The time budget for a full array under the original joint oracle
    and the actual bounded-support premise, before the external OR. -/
theorem joint_rows [Fact p.Prime] (m g : ℕ)
    (oracle : JointOracle (Bridge.Head p a b) (Bridge.Block p w) (Bridge.Block p c) B)
    (hB : 0 < B) (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p ((a+b+w)*s i) (d i)) (G : ∀ i, Rows p (j i) (d i))
    (ht : Ready n d e T) (hh : MatrixOK n d e (fun i => (a+b+w)*s i) H)
    (hg : MatrixOK n d e j G) (ss : Short n s) (fs : FastN n e s)
    (hj : ∀ i, j i ≤ c*s i)
    (hn : ∀ i, n i ≤ B^s i) (hb : ∀ i, p^(w*s i)*B^s i ≤ t i)
    (hc : ∀ i, n i * p ^ ((a+b)*s i) ≤ t i)
    (hr : ∀ i, Regular (T i) p g) (hu : ∀ i, Unique (T i) (H i))
    (hz : ∀ i, potential (T i) (H i) (G i) m = 0) :
    Can n e t (fun i => .tab fun k => .num (row (T i) (PaDetect.post (T i) (H i) (G i)) k)) := by
  let K := 2*p^m
  have support_bound := fun i => support_cap (T i) (H i) (G i) m (hu i)
    (hr i).2.1 (hr i).2.2.1 (hz i)
  obtain ⟨env, ce, he, read⟩ := Joint.Final.many (len := fun _ => Detect.width K)
    (f := fun i => Detect.powers K Prod.fst (T i).l)
    (g := fun i => Detect.powers K Prod.snd (T i).r)
    (t := t) oracle hB ht hh hg ss fs hu hj hn hb (Slow.const _) (FastN.const _)
    (Detect.powers_ok K Prod.fst _ ht.left.mode ht.left.poly)
    (Detect.powers_ok K Prod.snd _ ht.right.mode ht.right.poly)
  exact Tensor.serial ce
    (keep_rows _ (fun i => PaDetect.post (T i) (H i) (G i)) he read ht ss fs hc
      (PaDetect.post_fast T H G K ht support_bound))

end Boost.Offset.OutputRows

#print axioms Boost.Offset.OutputRows.row_pos
#print axioms Boost.Offset.OutputRows.keep_rows
#print axioms Boost.Offset.OutputRows.joint_rows
