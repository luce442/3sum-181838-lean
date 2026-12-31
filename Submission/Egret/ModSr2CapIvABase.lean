/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvABase of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapDualSound
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part A: helpers (ModSr2CapIvABase)

Membership lemmas for the `Sr2Cap` interval helpers of ModSr2CapForms (`ofQ`, `ofI`, `addI`,
`isub`, `divN`, `pt`, `lower`, `minLo`, `posMaxL`), used by the soundness proofs of `dual`,
`corners`, `cornerEdges` and `edgeIter` (ModSr2CapIvADual, ModSr2CapIvACorner,
ModSr2CapIvAEdges).
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvABase

theorem sr2IvA_T : (0 : ℝ) < (srTick : ℝ) := srTick_real_pos

theorem sr2IvA_mem_ofQ {a b : ℤ} (hb : 0 < b) : (ofQ a b).mem ((a : ℝ) / (b : ℝ)) :=
  mem_ofDiv hb

theorem sr2IvA_mem_ofI (n : ℤ) : (ofI n).mem (n : ℝ) := mem_ofInt n

theorem sr2IvA_mem_addI {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (addI I n).mem (x + n) := by
  obtain ⟨h1, h2⟩ := h
  simp only [addI, mem]; push_cast
  constructor <;> nlinarith

theorem sr2IvA_mem_isub {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (isub n I).mem ((n : ℝ) - x) := sr2DS_mem_isub h

theorem sr2IvA_mem_divN {I : SrIval} {x : ℝ} {b : ℤ} (hb : 0 < b) (h : I.mem x) :
    (divN I b).mem (x / b) := by
  have := mem_divInt (J := ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩) (b := b) h
    (by simp [divInt, hb])
  exact this.2

theorem sr2IvA_mem_pt (m : ℤ) : (pt m).mem ((m : ℝ) / srTick) := by
  simp only [pt, mem, div_mul_cancel₀ _ sr2IvA_T.ne', le_refl, and_self]

/-- Comparison of two enclosed reals through their interval ends. -/
theorem sr2IvA_le {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) (h : I.hi ≤ J.lo) :
    x ≤ y := by
  have h' : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast h
  have := hx.2.trans (h'.trans hy.1)
  exact le_of_mul_le_mul_right this sr2IvA_T

theorem sr2IvA_le_hi {I : SrIval} {x y : ℝ} (hy : I.mem y) (h : x * srTick ≤ I.lo) : x ≤ y :=
  le_of_mul_le_mul_right (h.trans hy.1) sr2IvA_T

theorem sr2IvA_lt_of_lo {I : SrIval} {x : ℝ} (hx : I.mem x) {c : ℤ} (h : c < I.lo) :
    (c : ℝ) < x * srTick := by
  have : (c : ℝ) < I.lo := by exact_mod_cast h
  linarith [hx.1]

theorem sr2IvA_pos {I : SrIval} {x : ℝ} (hx : I.mem x) (h : 0 < I.lo) : 0 < x :=
  pos_of_lo_pos hx h

theorem sr2IvA_nonneg {I : SrIval} {x : ℝ} (hx : I.mem x) (h : 0 ≤ I.lo) : 0 ≤ x :=
  nonneg_of_lo_nonneg hx h

/-- `1 ≤ x` from `srTick ≤ lo`. -/
theorem sr2IvA_one_le {I : SrIval} {x : ℝ} (hx : I.mem x) (h : srTick ≤ I.lo) : 1 ≤ x := by
  have h' : (srTick : ℝ) ≤ I.lo := by exact_mod_cast h
  have := h'.trans hx.1
  nlinarith [sr2IvA_T]

theorem sr2IvA_lt_one {I : SrIval} {x : ℝ} (hx : I.mem x) (h : I.hi < srTick) : x < 1 :=
  lt_one_of_hi_lt hx h

/-- A real `w` below a lower end: `w * T ≤ (lower I).hi` and `x ∈ I` give `w ≤ x`. -/
theorem sr2IvA_le_lower {I : SrIval} {x w : ℝ} (hx : I.mem x) (hw : w * srTick ≤ (lower I).hi) :
    w ≤ x := sr2IvA_le_hi hx hw

private theorem sr2IvA_foldl_min_le (l : List SrIval) (m : ℤ) :
    l.foldl (fun m I => min m I.lo) m ≤ m := by
  induction l generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)

/-- `minLo a l` is a point at most every lower end. -/
theorem sr2IvA_minLo_le_a (a : SrIval) (l : List SrIval) : (minLo a l).hi ≤ a.lo :=
  sr2IvA_foldl_min_le l a.lo

theorem sr2IvA_minLo_le_mem (a : SrIval) (l : List SrIval) {J : SrIval} (hJ : J ∈ l) :
    (minLo a l).hi ≤ J.lo := by
  simp only [minLo, pt]
  generalize a.lo = m
  induction l generalizing m with
  | nil => simp at hJ
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hJ with h | h
    · subst h
      exact (sr2IvA_foldl_min_le _ _).trans (min_le_right _ _)
    · exact ih h _

theorem sr2IvA_minLo_lo (a : SrIval) (l : List SrIval) : (minLo a l).lo = (minLo a l).hi := rfl

theorem sr2IvA_lower_hi (I : SrIval) : (lower I).hi = I.lo := rfl
theorem sr2IvA_lower_lo (I : SrIval) : (lower I).lo = I.lo := rfl

private theorem sr2IvA_foldl_max_ge (Is : List SrIval) (m : ℤ) :
    m ≤ Is.foldl (fun m I => max m I.hi) m := by
  induction Is generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)

private theorem sr2IvA_foldl_max_mono (Is : List SrIval) {m m' : ℤ} (h : m ≤ m') :
    Is.foldl (fun m I => max m I.hi) m ≤ Is.foldl (fun m I => max m I.hi) m' := by
  induction Is generalizing m m' with
  | nil => simpa
  | cons J l ih => simp only [List.foldl_cons]; exact ih (max_le_max h le_rfl)

/-- `posMaxL` bounds the `foldr max 0` of enclosed reals. -/
theorem sr2IvA_posMaxL {Is : List SrIval} {xs : List ℝ}
    (h : List.Forall₂ (fun I x => SrIval.mem I x) Is xs) :
    xs.foldr max 0 * srTick ≤ ((posMaxL Is).lo : ℝ) := by
  simp only [posMaxL, pt]
  suffices ∀ (m : ℤ) (a : ℝ), a * srTick ≤ m →
      xs.foldr max a * srTick ≤ (Is.foldl (fun m I => max m I.hi) m : ℤ) from
    this 0 0 (by simp)
  induction h with
  | nil => intro m a ha; simpa using ha
  | @cons I x Is xs hIx _ ih =>
    intro m a ha
    simp only [List.foldr_cons, List.foldl_cons]
    rw [max_mul_of_nonneg _ _ sr2IvA_T.le]
    apply max_le
    · have h1 := sr2IvA_foldl_max_ge Is (max m I.hi)
      have h2 : (I.hi : ℝ) ≤ (max m I.hi : ℤ) := by exact_mod_cast le_max_right m I.hi
      have h3 : ((max m I.hi : ℤ) : ℝ) ≤ (Is.foldl (fun m I => max m I.hi) (max m I.hi) : ℤ) := by
        exact_mod_cast h1
      linarith [hIx.2]
    · exact ih (max m I.hi) a (ha.trans (by exact_mod_cast le_max_left m I.hi))

theorem sr2IvA_posMaxL_pt (Is : List SrIval) : (posMaxL Is).lo = (posMaxL Is).hi := rfl

end Sr2IvABase

end Modular
end APSPResearch
