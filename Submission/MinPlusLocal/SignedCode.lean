/-
  Fixed columns and injective carry coding for the upstream signed lift.
  SPDX-License-Identifier: Apache-2.0

  This file uses LiftCore directly. Its last theorem proves uniqueness for
  the exact carry code in that file, independently of the Std-only proof.
-/
import Submission.Boost.LiftCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
open Finset ThreeSum ThreeSum.TernarySignedDigits ThreeSum.TernarySignedReduction
open ThreeSum.TernarySignedLayout ThreeSum.TernaryCarryCode
namespace Boost.Column
open Lift

def onLeft (i : ℕ) : Prop := side 0 i ∧ side 2 i
def onRight (i : ℕ) : Prop := ¬side 0 i ∧ side 2 i
def onTarget (i : ℕ) : Prop := ¬side 2 i

theorem roles (i : ℕ) :
    (onLeft i ↔ i % 4 = 0) ∧ (onRight i ↔ i % 4 = 1) ∧ (onTarget i ↔ 2 ≤ i % 4) := by
  simp only [onLeft,onRight,onTarget,side,digit,quotient]
  norm_num
  omega

variable {κ b : ℕ}

/-- Only within-column distinctness is required. -/
structure Separated (u : Input κ) : Prop where
  left : ∀ i j : Fin u.n, onLeft i.val → onLeft j.val → u.x i = u.x j → i = j
  right : ∀ i j : Fin u.n, onRight i.val → onRight j.val → u.x i = u.x j → i = j
  target : ∀ i j : Fin u.n, onTarget i.val → onTarget j.val → u.x i = u.x j → i = j

theorem digits_equal {base J x y : ℕ} (hx : x < base^J) (hy : y < base^J)
    (h : ∀ j < J, (digit base x j : ℤ) = (digit base y j : ℤ)) : x = y := by
  apply Int.ofNat_inj.mp
  rw [← evaluate_digits_of_lt hx, ← evaluate_digits_of_lt hy]
  exact sum_congr rfl fun j hj => congrArg (fun a : ℤ => a * (base : ℤ)^j) (h j (mem_range.mp hj))

theorem input_bound (u : Input κ) (i : Fin u.n) : |u.x i| ≤ ((u.n^κ : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast u.mag i

theorem left_eq (hb : 0 < b) (u : Input κ) (i j : Fin u.n)
    (eq : mode (2^b) (left b u i) = mode (2^b) (left b u j)) : u.x i = u.x j := by
  have he := mode_inj (g := 2^b) (fun r => (left_bound hb u i r).trans (by omega))
    (fun r => (left_bound hb u j r).trans (by omega)) eq
  have cap := capacity κ u.n hb
  have hx := input_bound u i
  have hy := input_bound u j
  have hs : shiftOne (u.n^κ) (u.x i) = shiftOne (u.n^κ) (u.x j) := by
    apply digits_equal (shiftOne_lt hx cap) (shiftOne_lt hy cap)
    intro r hr
    have point := congrFun he ⟨r,by unfold dim; omega⟩
    simpa [left,flatten,feature,hr,leftRaw] using point
  have hx' := shiftOne_cast hx
  have hy' := shiftOne_cast hy
  omega

theorem right_eq (hb : 0 < b) (u : Input κ) (i j : Fin u.n)
    (eq : mode (2^b) (right b u i) = mode (2^b) (right b u j)) : u.x i = u.x j := by
  have he := mode_inj (g := 2^b) (fun r => (right_bound hb u i r).trans (by omega))
    (fun r => (right_bound hb u j r).trans (by omega)) eq
  have cap := capacity κ u.n hb
  have hx : |-(u.x i)| ≤ ((u.n^κ : ℕ) : ℤ) := by rw [abs_neg]; exact input_bound u i
  have hy : |-(u.x j)| ≤ ((u.n^κ : ℕ) : ℤ) := by rw [abs_neg]; exact input_bound u j
  have hs : shiftTwo (u.n^κ) (-(u.x i)) = shiftTwo (u.n^κ) (-(u.x j)) := by
    apply digits_equal (shiftTwo_lt hx cap) (shiftTwo_lt hy cap)
    intro r hr
    have point := congrFun he ⟨r,by unfold dim; omega⟩
    simpa [right,flatten,feature,hr,rightRaw] using point
  have hx' := shiftTwo_cast hx
  have hy' := shiftTwo_cast hy
  omega

theorem target_eq (hb : 0 < b) (u : Input κ) (i j : Fin u.n) (q : ℕ)
    (eq : mode (2^b) (target b u q i) = mode (2^b) (target b u q j)) : u.x i = u.x j := by
  have he := mode_inj (g := 2^b) (fun r => (target_bound hb u q i r).trans (by omega))
    (fun r => (target_bound hb u q j r).trans (by omega)) eq
  have cap := capacity κ u.n hb
  have hx := input_bound u i
  have hy := input_bound u j
  have hs : shiftOne (u.n^κ) (u.x i) = shiftOne (u.n^κ) (u.x j) := by
    apply digits_equal (shiftOne_lt hx cap) (shiftOne_lt hy cap)
    intro r hr
    have point := congrFun he ⟨r,by unfold dim; omega⟩
    simpa [target,flatten,feature,hr,requesterRaw] using point
  have hx' := shiftOne_cast hx
  have hy' := shiftOne_cast hy
  omega

theorem carry_digit {J i : ℕ} (q : ℕ) (h : i < J) :
    carryAt (carryFromCode J q) i = (digit 2 q i : ℤ) := by
  simp [carryAt,carryFromCode,h,show i < J+1 by omega]

/-- Two valid codes giving the same scalar target are identical. -/
theorem carry_unique (hb : 0 < b) (u : Input κ) (i : Fin u.n)
    (q r : Fin (2^width κ b u.n)) (hq : digit 2 q.val 0 = 0) (hr : digit 2 r.val 0 = 0)
    (eq : mode (2^b) (target b u q.val i) = mode (2^b) (target b u r.val i)) : q = r := by
  let J := width κ b u.n
  have he := mode_inj (g := 2^b) (fun j => (target_bound hb u q.val i j).trans (by omega))
    (fun j => (target_bound hb u r.val i j).trans (by omega)) eq
  apply Fin.ext
  apply digits_equal q.isLt r.isLt
  intro j
  induction j with
  | zero =>
    intro _
    rw [hq,hr]
  | succ j ih =>
    intro hj
    have lo : j < J := Nat.lt_of_succ_lt hj
    have hi : j+1 < J := hj
    have old := ih lo
    have point := congrFun he ⟨j,by unfold dim; omega⟩
    have lo' : j < width κ b u.n := lo
    simp only [target,flatten,feature,dif_pos lo',requesterRaw] at point
    rw [carry_digit _ hi, carry_digit _ lo, carry_digit _ hi, carry_digit _ lo] at point
    apply mul_left_cancel₀ (show ((2^b : ℕ) : ℤ) ≠ 0 by positivity)
    rw [old] at point
    linarith only [point]

end Boost.Column

#print axioms Boost.Column.roles
#print axioms Boost.Column.left_eq
#print axioms Boost.Column.right_eq
#print axioms Boost.Column.target_eq
#print axioms Boost.Column.carry_unique
