/-
  All targets of three interleaved columns, using the exact signed lift.
  SPDX-License-Identifier: Apache-2.0

  Column roles use two fixed bit tests. Each equality has one carry code,
  and all eligible pairs have the same left, right and target roles for all
  codes. No summation over the overlapping color choices is needed.
-/
import Submission.MinPlusLocal.SignedCode
import Submission.MinPlusLocal.AllCounts
import Submission.Offset.FinishLift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open scoped Classical
open Finset ThreeSum.TernarySignedDigits
namespace Boost.Column
open Lift Offset Offset.CountRows
variable {κ b : ℕ}

def good (u : Input κ) (k : Fin u.n) (r : Offset.Record u.n) : Prop :=
  onLeft r.1.val ∧ onRight r.2.val ∧ onTarget k.val ∧
  u.x r.1 + u.x r.2 + u.x k = 0

def answer (u : Input κ) (k : Fin u.n) : ℤ :=
  ∑ r : Offset.Record u.n, if good u k r then 1 else 0

def output (u : Input κ) : Val := numbers (answer u)

theorem distinct (hb : 0 < b) (u : Input κ) (sep : Separated u) (q : ℕ) :
    Distinct (trial b u 0 2 2 q) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj eq
    exact sep.left i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 (left_eq hb u i j eq)
  · intro i hi j hj eq
    exact sep.right i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 (right_eq hb u i j eq)
  · intro i hi j hj eq
    exact sep.target i j (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1 (target_eq hb u i j q eq)

theorem hit_iff (hb : 0 < b) (u : Input κ) (k : Fin u.n) (r : Offset.Record u.n) :
    good u k r ↔ ∃ q : Fin (2^width κ b u.n), contributes (trial b u 0 2 2 q.val) k r := by
  unfold good
  rw [sum_iff u hb r.1 r.2 k]
  simp only [contributes,trial,mem_filter,mem_univ,true_and,onLeft,onRight,onTarget]
  constructor
  · rintro ⟨hl,hr,hu,q,hq,he⟩
    exact ⟨q,⟨hu,hu,hq⟩,hl,hr,he⟩
  · rintro ⟨q,⟨hu,_,hq⟩,hl,hr,he⟩
    exact ⟨hl,hr,hu,q,hq,he⟩

theorem hit_unique (hb : 0 < b) (u : Input κ) (k : Fin u.n) (r : Offset.Record u.n)
    (q q' : Fin (2^width κ b u.n)) (hl : contributes (trial b u 0 2 2 q.val) k r)
    (hr : contributes (trial b u 0 2 2 q'.val) k r) : q = q' := by
  exact carry_unique hb u k q q' (mem_filter.mp hl.1).2.2.2 (mem_filter.mp hr.1).2.2.2
    (hl.2.2.2.symm.trans hr.2.2.2)

theorem per_pair (hb : 0 < b) (u : Input κ) (k : Fin u.n) (r : Offset.Record u.n) :
    (∑ q : Fin (2^width κ b u.n), if contributes (trial b u 0 2 2 q.val) k r
        then (1 : ℤ) else 0) = if good u k r then 1 else 0 := by
  by_cases h : good u k r
  · obtain ⟨q,hq⟩ := (hit_iff hb u k r).mp h
    rw [sum_eq_single q]
    · simp [hq,h]
    · intro y _ hne
      exact if_neg (fun hy => hne (hit_unique hb u k r y q hy hq))
    · simp
  · have miss (q : Fin (2^width κ b u.n)) :
        ¬contributes (trial b u 0 2 2 q.val) k r :=
      fun hq => h ((hit_iff hb u k r).mpr ⟨q,hq⟩)
    simp [miss,h]

theorem sum_counts (hb : 0 < b) (u : Input κ) (k : Fin u.n) :
    (∑ q : Fin (2^width κ b u.n), total (trial b u 0 2 2 q.val) k) = answer u k := by
  simp only [total,answer]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => per_pair hb u k r

section
variable {I : Type} {n len t : I → ℕ} {e : I → Val}

/-- Build the carry tables once. Summing each column of this table reads
    only n * len cells, even though the bodies cost len * t in total. -/
theorem collect (pl : Poly n len) (fl : FastN n e len) (lenpos : ∀ i, 0 < len i)
    (cost : ∀ i, n i ≤ t i) (positive : ∀ i, 0 < t i)
    (f : ∀ i, Fin (len i) → Fin (n i) → ℤ)
    (body : Can (n ∘ Sigma.fst) (ext e len) (t ∘ Sigma.fst)
      (fun j => numbers (f j.1 j.2))) :
    Can n e (fun i => len i * t i) (fun i => numbers (fun z => ∑ q, f i q z)) := by
  let v := (Sigma.fst : Idx n → I)
  let l := len ∘ v
  let w := (Sigma.fst : Idx l → Idx n)
  let data i := Val.tab fun q => numbers (f i q)
  let env i := (e i).pair (data i)
  have built : Can n e (fun i => len i * t i) env :=
    Tensor.keep (Can.tabBound pl fl (fun i q => numbers (f i q)) positive body)
  have fe : Fast n env e := Can.fst _ _
  have fd : Fast n env data := Can.snd _ _
  have fLen : FastN n env len := Fast.comp fe fl
  have index : FastN (n ∘ v ∘ w) (ext (ext env n) l) (fun j => j.1.2.val) :=
    Fast.extend (FastN.idx (e := env) (n := n) (len := n)) l
  have read : Fast (n ∘ v ∘ w) (ext (ext env n) l)
      (fun j => numbers (f j.1.1 j.2)) :=
    Fast.get (len := l ∘ w) (f := fun j q => numbers (f j.1.1 q))
      (Fast.extend (Fast.extend fd n) l) (fun j => j.2) FastN.idx ((pl.comp v).comp w)
  have element : FastZ (n ∘ v ∘ w) (ext (ext env n) l) (fun j => f j.1.1 j.2 j.1.2) :=
    Fast.get (len := n ∘ v ∘ w) (f := fun j z => Val.num (f j.1.1 j.2 z))
      read (fun j => j.1.2) index (((Poly.self n).comp v).comp w)
  have sums : Can (n ∘ v) (ext env n) l (fun j => .num (∑ q, f j.1 q j.2)) :=
    Can.sum (pl.comp v) (Fast.extend fLen n) (fun j q => f j.1 q j.2) element
  refine Tensor.serial built ?_
  have all := Can.tabBound (Poly.self n) Can.size
    (fun i z => Val.num (∑ q, f i q z)) lenpos sums
  apply all.le
  intro i
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (cost i)

end
end Boost.Column

#print axioms Boost.Column.distinct
#print axioms Boost.Column.sum_counts
#print axioms Boost.Column.collect

namespace Boost.Column
open Lift Offset Offset.CountRows
variable {κ b p k R : ℕ} [Fact p.Prime]
  {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {s t : ℕ → ℕ}
  {I : Type} {u : I → Input κ} {e : I → Val}

/-- A single fixed role pattern; the original trial coloring loop is gone. -/
theorem lift_counts (hb : 0 < b) (hp : 4*2^b < p)
    (h : IsolatedCounts p (2^b) P) (hs : Short id s)
    (fs : FastN (Input.n (κ := κ)) Input.env (s ∘ Input.n))
    (safe : Finish.Safe p κ b k R P s t)
    (fu : access u e) (sep : ∀ i, Separated (u i)) :
    Can (size u) e (Finish.cost κ b t ∘ size u) (fun i => output (u i)) := by
  let n := size u
  let len i := 2^width κ b (n i)
  have pl : Poly n len := (width_short κ b n).pow 2
  have fl : FastN n e len := (FastN.const 2).pow (width_fast κ b) (width_short κ b n).slow
  have le (i : I) : len i * t (n i) ≤ Finish.cost κ b t (n i) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  let v := fun j : Idx len => u j.1
  have fv : access v (ext e len) := Fast.extend fu len
  have hs' : Short (size v) (s ∘ size v) := hs.comp (size v)
  have fs' : FastN (size v) (ext e len) (s ∘ size v) := Fast.comp fv (fs.pull v)
  let T := fun j : Idx len => trial b (v j) 0 2 2 j.2.val
  have readyT : Ready (size v) (fun j => dim κ b (v j).n) (ext e len) T :=
    ready hb fv (FastN.const 0) (Short.const 0) (FastN.const 2) (Short.const 2)
      (FastN.const 2) (Short.const 2) (FastN.idx (n := n) (e := e) (len := len)) pl.index
  have ct := all_counts h R (by omega) (t := t ∘ size v) T readyT
    (hs'.mul k) ((FastN.const k).mul fs') hs' fs' (fun _ => safe.pred _)
    (fun _ => Finish.regular hb hp _ _ _ _ _) (fun j => distinct hb _ (sep j.1) _)
    (fun _ => safe.cost _) (fun _ => safe.shrink _)
  have all := collect pl fl (fun _ => Nat.pow_pos (by decide : 0 < 2)) (t := t ∘ n)
    (fun _ => safe.cost _) (fun _ => safe.pos _)
    (fun i q => total (trial b (u i) 0 2 2 q.val)) ct
  apply (all.le le).congr
  intro i
  unfold output numbers
  apply congrArg (Val.tab (k := (u i).n))
  funext z
  exact congrArg Val.num (sum_counts hb (u i) z)

end Boost.Column

#print axioms Boost.Column.lift_counts
