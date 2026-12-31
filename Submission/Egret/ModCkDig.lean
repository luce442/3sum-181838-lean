/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModCkDig of the Egret APSP proof (verifier PR #444). -/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Ring.GeomSum
set_option maxHeartbeats 1800000

/-!
# ModCk: the digit test of the Kronecker certificate

`Sdig W d n = Σ_{f<n} d f 2^{W f}` (clean digits `d f < 2^W`).  If `Y = Sdig` and
`Y &&& biasN W n = biasN W n` (every field's top bit set), every digit is `≥ 2^{W-1}`.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open Finset

def Sdig (W : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ f ∈ range n, d f * 2 ^ (W * f)

theorem Sdig_succ' (W : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    Sdig W d (n + 1) = d 0 + 2 ^ W * Sdig W (fun f => d (f + 1)) n := by
  unfold Sdig
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl; intro f _
    rw [Nat.mul_succ, pow_add]; ring

theorem testBit_Sdig (W : ℕ) (d : ℕ → ℕ) (hd : ∀ f, d f < 2 ^ W) :
    ∀ n f j, f < n → j < W → (Sdig W d n).testBit (W * f + j) = (d f).testBit j := by
  intro n
  induction n generalizing d with
  | zero => intro f j hf; omega
  | succ n ih =>
    intro f j hf hj
    rw [Sdig_succ', Nat.add_comm, Nat.testBit_two_pow_mul_add _ (hd 0)]
    rcases f with _ | f
    · simp [hj]
    · have h1 : ¬ (W * (f + 1) + j < W) := by rw [Nat.mul_succ]; omega
      rw [if_neg h1]
      have : W * (f + 1) + j - W = W * f + j := by rw [Nat.mul_succ]; omega
      rw [this]
      exact ih (fun f => d (f + 1)) (fun f => hd _) f j (by omega) hj

/-- Closed-form bias: the top bit of each of the first `n` fields. -/
def biasN (W n : ℕ) : ℕ := 2 ^ (W - 1) * (((2 ^ W) ^ n - 1) / (2 ^ W - 1))

theorem biasN_eq (W n : ℕ) (hW : 1 ≤ W) : biasN W n = Sdig W (fun _ => 2 ^ (W - 1)) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  unfold biasN Sdig
  rw [← Nat.geomSum_eq h2 n, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [← pow_mul]

theorem digits_top (W n : ℕ) (hW : 1 ≤ W) (d : ℕ → ℕ) (hd : ∀ f, d f < 2 ^ W) (Y : ℕ)
    (hY : Y = Sdig W d n) (h : Y &&& biasN W n = biasN W n) : ∀ f < n, 2 ^ (W - 1) ≤ d f := by
  intro f hf
  have hb : (2 ^ (W - 1) : ℕ) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbit : (biasN W n).testBit (W * f + (W - 1)) = true := by
    rw [biasN_eq W n hW, testBit_Sdig W (fun _ => 2 ^ (W - 1)) (fun _ => hb) n f (W - 1) hf (by omega)]
    simp [Nat.testBit_two_pow_self]
  have h2 : Y.testBit (W * f + (W - 1)) = true := by
    have := congrArg (fun x => x.testBit (W * f + (W - 1))) h
    simp only [Nat.testBit_land, hbit, Bool.and_true] at this
    exact this
  rw [hY, testBit_Sdig W d hd n f (W - 1) hf (by omega)] at h2
  by_contra hlt
  simp only [not_le] at hlt
  have : (d f).testBit (W - 1) = false := by
    exact Nat.testBit_lt_two_pow hlt
  rw [this] at h2; exact absurd h2 (by simp)

end Ck
end Modular
end APSPResearch
