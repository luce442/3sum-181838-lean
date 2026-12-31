/-
  Exact counts per target after injective isolation.
  SPDX-License-Identifier: Apache-2.0

  Adapted from the PaPost and PaDetect interface (Copyright 2026 Tao He).
  Retain one row per original target and replace support membership by the
  exact determinant quotient in CountMode.
-/
import Submission.MinPlusLocal.QueryRows
import Submission.MinPlusLocal.CountMode
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open Finset
namespace Boost.Offset.CountRows
open OutputRows PaDetect
open Detect (Value)

variable {p a b u w c B : ℕ} [NeZero p]

def contributes {n d : ℕ} (T : Trial n d) (k : Fin n) (r : Record n) : Prop :=
  k ∈ T.Us ∧ r.1 ∈ T.Ls ∧ r.2 ∈ T.Rs ∧ T.l r.1 + T.r r.2 = T.u k

def total {n d : ℕ} (T : Trial n d) (k : Fin n) : ℤ :=
  ∑ r : Record n, if contributes T k r then 1 else 0

def table {n d : ℕ} (T : Trial n d) := Val.tab fun k => .num (total T k)

def mass {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d)
    (G : Rows p j d) (q : Request p n (u*s)) : ℤ :=
  ((records T H G q).filter (fun r => recMode T r = T.u q.1)).card

/-- Every matching pair occurs in exactly one prefix for this target. -/
theorem row_count {n d j s : ℕ} (T : Trial n d) (H : Rows p ((u+w)*s) d)
    (G : Rows p j d) (k : Fin n) (ok : T.Sound) :
    row T (mass T H G) k = total T k := by
  let label (r : Record n) := pref (u := u) (w := w) (s := s) (hash H (T.L r.1))
  have expand (z : Fin (u*s) → ZMod p) :
      (if k ∈ T.Us then mass T H G (k,z) else 0) =
      ∑ r : Record n, if contributes T k r ∧ label r = z then (1 : ℤ) else 0 := by
    by_cases hk : k ∈ T.Us
    · have he :
          ((records T H G (k,z)).filter (fun r => recMode T r = T.u k)) =
          univ.filter (fun r => contributes T k r ∧ label r = z) := by
        apply Finset.ext
        intro r
        rw [mem_filter, mem_filter, mem_records]
        unfold contributes recMode
        constructor
        · rintro ⟨⟨hl,hr,hlb,_,_⟩,hit⟩
          exact ⟨mem_univ _,⟨hk,hl,hr,hit⟩,hlb⟩
        · rintro ⟨_,⟨_,hl,hr,hit⟩,hlb⟩
          have sound := ok _ hl _ hr _ hk hit
          exact ⟨⟨hl,hr,hlb,
            (hash_add H _ _).symm.trans (congrArg (hash H) sound),
            (hash_add G _ _).symm.trans (congrArg (hash G) sound)⟩,hit⟩
      rw [if_pos hk, ← sum_filter]
      unfold mass
      simp only [he, sum_const, nsmul_eq_mul, mul_one]
    · simp [hk,contributes]
  unfold row total
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases hit : contributes T k r <;> simp [hit]

variable {I : Type} {n d j s t : I → ℕ} {e : I → Val}

omit [NeZero p] in
theorem mass_eval (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (q : ∀ i, Request p (n i) (u*s i)) (K : ℕ)
    (pl : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).l z.2).natAbs))
    (pr : Poly (n ∘ Sigma.fst) (fun z : Idx n => ((T z.1).r z.2).natAbs))
    (ht : Value n e (fun i => (T i).u (q i).1))
    (h : Fast n e (fun i => data K (T i) (H i) (G i) (q i)))
    (hs : ∀ i, (support (T i) (H i) (G i) (q i)).card ≤ K) :
    FastZ n e (fun i => mass (T i) (H i) (G i) (q i)) := by
  refine Detect.Count.frequency_fast (fun i => records (T i) (H i) (G i) (q i))
    (fun i => recMode (T i)) _ K ht hs ?_
  intro k hk
  simp_rw [moment_channels]
  apply Value.sum
  intro x hx
  have hxl := mem_range.mp hx
  exact (Value.mul ⟨channel_read T H G q K h x (k-x) (by omega) (by omega),
    channel_poly T H G q pl pr x (k-x)⟩ (Value.const _))

theorem mass_fast (T : ∀ i, Trial (n i) (d i)) (H : ∀ i, Rows p ((u+w)*s i) (d i))
    (G : ∀ i, Rows p (j i) (d i))
    (K : ℕ) (hr : Ready n d e T)
    (hs : ∀ i q, q ∈ requests p (u*s i) (T i) → (support (T i) (H i) (G i) q).card ≤ K) :
    FastZ (n ∘ Sigma.fst) (fun a : ReqIdx p (fun i => u*s i) T =>
      .pair (ext e n ⟨a.1,a.2.val.1⟩) (data K (T a.1) (H a.1) (G a.1) a.2.val))
      (fun a => mass (T a.1) (H a.1) (G a.1) a.2.val) := by
  let proj : ReqIdx p (fun i => u*s i) T → I := Sigma.fst
  let ix (z : ReqIdx p (fun i => u*s i) T) : Idx n := ⟨z.1,z.2.val.1⟩
  let v (z : Idx (n ∘ proj)) : Idx n := ⟨proj z.1,z.2⟩
  refine mass_eval (n := n ∘ proj) (d := d ∘ proj) (j := j ∘ proj) (s := s ∘ proj)
    (fun z => T (proj z)) (fun z => H (proj z)) (fun z => G (proj z))
    (fun z => z.2.val) K (hr.left.poly.comp v) (hr.right.poly.comp v) ?_ (Can.snd _ _)
    (fun z => hs _ _ z.2.property)
  exact ⟨Fast.comp (Can.fst _ _) (Fast.pull hr.target.mode ix), hr.target.poly.comp ix⟩

open Joint in
theorem joint_counts [Fact p.Prime] (m g : ℕ)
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
    Can n e t (fun i => table (T i)) := by
  let K := 2*p^m
  have support_bound := fun i => support_cap (T i) (H i) (G i) m (hu i)
    (hr i).2.1 (hr i).2.2.1 (hz i)
  obtain ⟨env, ce, he, read⟩ := Joint.Final.many (len := fun _ => Detect.width K)
    (f := fun i => Detect.powers K Prod.fst (T i).l)
    (g := fun i => Detect.powers K Prod.snd (T i).r)
    (t := t) oracle hB ht hh hg ss fs hu hj hn hb (Slow.const _) (FastN.const _)
    (Detect.powers_ok K Prod.fst _ ht.left.mode ht.left.poly)
    (Detect.powers_ok K Prod.snd _ ht.right.mode ht.right.poly)
  have kept := keep_rows _ (fun i => mass (T i) (H i) (G i)) he read ht ss fs hc
      (mass_fast T H G K ht support_bound)
  apply (Tensor.serial ce kept).congr
  intro i
  apply congrArg Val.tab
  funext k
  exact congrArg Val.num (row_count (T i) (H i) (G i) k (hr i).2.2.2.1)

end Boost.Offset.CountRows

#print axioms Boost.Offset.CountRows.row_count
#print axioms Boost.Offset.CountRows.mass_fast
#print axioms Boost.Offset.CountRows.joint_counts
