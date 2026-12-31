/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKZEq of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKZ
set_option maxHeartbeats 1800000

/-! # CapK (part 1b): `Zp.dec` commutes with every operation -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

@[simp] theorem bsel_true {α : Sort _} (t e : α) : bsel true t e = t := rfl
@[simp] theorem bsel_false {α : Sort _} (t e : α) : bsel false t e = e := rfl
theorem bsel_eq_ite {α : Sort _} (c : Bool) (t e : α) : bsel c t e = if c = true then t else e := by
  cases c <;> rfl
theorem bsel_eq_cond {α : Type _} (c : Bool) (t e : α) : bsel c t e = cond c t e := by
  cases c <;> rfl
@[simp] theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
@[simp] theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
@[simp] theorem obind_eq {α β : Type} (o : Option α) (k : α → Option β) : obind o k = o.bind k := by
  cases o <;> rfl
@[simp] theorem oall_none {α : Type} (k : α → Bool) : oall none k = false := rfl
@[simp] theorem oall_some {α : Type} (a : α) (k : α → Bool) : oall (some a) k = k a := rfl

@[simp] theorem nat_div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] theorem nat_sub_eq' (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] theorem dec_mk (p n : ℕ) : (Zp.dec ⟨p, n⟩) = (p : ℤ) - n := rfl
@[simp] theorem dec_encZ (z : ℤ) : (encZ z).dec = z := by
  simp only [encZ, Zp.dec]; omega
@[simp] theorem dec_z0 : z0.dec = 0 := rfl
@[simp] theorem dec_zadd (a b : Zp) : (zadd a b).dec = a.dec + b.dec := by
  simp only [zadd, Zp.dec, Nat.add_eq]; push_cast; ring
@[simp] theorem dec_zsub (a b : Zp) : (zsub a b).dec = a.dec - b.dec := by
  simp only [zsub, Zp.dec, Nat.add_eq]; push_cast; ring
@[simp] theorem dec_zneg (a : Zp) : (zneg a).dec = -a.dec := by
  simp only [zneg, Zp.dec]; ring
@[simp] theorem dec_zmul (a b : Zp) : (zmul a b).dec = a.dec * b.dec := by
  simp only [zmul, Zp.dec, Nat.add_eq, Nat.mul_eq]; push_cast; ring
@[simp] theorem dec_zmulN (k : ℕ) (a : Zp) : (zmulN k a).dec = (k : ℤ) * a.dec := by
  simp only [zmulN, Zp.dec, Nat.mul_eq]; push_cast; ring
@[simp] theorem zle_eq (a b : Zp) : zle a b = decide (a.dec ≤ b.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zle, Zp.dec, Nat.add_eq, Nat.ble_eq]; omega
@[simp] theorem zlt_eq (a b : Zp) : zlt a b = decide (a.dec < b.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zlt, Zp.dec, Nat.add_eq, Nat.blt_eq]; omega
@[simp] theorem zeq_eq (a b : Zp) : zeq a b = decide (a.dec = b.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zeq, Zp.dec, Nat.add_eq, Nat.beq_eq]; omega
@[simp] theorem znn_eq (a : Zp) : znn a = decide (0 ≤ a.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [znn, Zp.dec, Nat.ble_eq]; omega
@[simp] theorem zpos_eq (a : Zp) : zpos a = decide (0 < a.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zpos, Zp.dec, Nat.blt_eq]; omega
@[simp] theorem dec_zmin (a b : Zp) : (zmin a b).dec = min a.dec b.dec := by
  simp only [zmin, bsel_eq_ite, zle_eq, decide_eq_true_eq]
  split <;> omega
@[simp] theorem dec_zmax (a b : Zp) : (zmax a b).dec = max a.dec b.dec := by
  simp only [zmax, bsel_eq_ite, zle_eq, decide_eq_true_eq]
  split <;> omega

theorem negdiv (k m : ℕ) (hm : 0 < m) : (-(k:ℤ)) / (m:ℤ) = -(((k + (m - 1)) / m : ℕ) : ℤ) := by
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  have h1 := Nat.div_add_mod (k + (m - 1)) m
  have h2 := Nat.mod_lt (k + (m - 1)) hm
  generalize (k + (m - 1)) / m = q at h1 h2 ⊢
  generalize (k + (m - 1)) % m = r at h1 h2 ⊢
  have h3 : ((m:ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  zify at h1 h2
  constructor <;> nlinarith

/-- `Int.ediv` of `p - n` by a natural, computed on naturals. -/
theorem ediv_nat (p n m : ℕ) : ((p : ℤ) - n) / (m : ℤ) =
    if n ≤ p then (((p - n) / m : ℕ) : ℤ) else -((((n - p) + (m - 1)) / m : ℕ) : ℤ) := by
  split
  · rename_i h
    rw [show ((p : ℤ) - n) = ((p - n : ℕ) : ℤ) by omega, Int.natCast_ediv]
  · rename_i h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · rw [show ((p : ℤ) - n) = -((n - p : ℕ) : ℤ) by omega, negdiv _ _ hm]

@[simp] theorem dec_zfdivN (a : Zp) (m : ℕ) : (zfdivN a m).dec = a.dec / (m : ℤ) := by
  conv_rhs => rw [Zp.dec, ediv_nat]
  simp only [zfdivN, bsel_eq_ite, Nat.ble_eq, nat_div_eq', nat_sub_eq', Nat.add_eq]
  split <;> simp

@[simp] theorem dec_zcdivN (a : Zp) (m : ℕ) : (zcdivN a m).dec = -((-a.dec) / (m : ℤ)) := by
  conv_rhs => rw [show -a.dec = (a.n : ℤ) - a.p by simp only [Zp.dec]; ring, ediv_nat]
  simp only [zcdivN, bsel_eq_ite, Nat.ble_eq, nat_div_eq', nat_sub_eq', Nat.add_eq]
  split <;> simp

@[simp] theorem dec_zediv (a b : Zp) : (zediv a b).dec = a.dec / b.dec := by
  simp only [zediv, bsel_eq_ite, Nat.ble_eq, nat_sub_eq']
  split
  · rename_i h
    rw [dec_zneg, dec_zfdivN, show b.dec = -((b.n - b.p : ℕ) : ℤ) by simp only [Zp.dec]; omega,
      Int.ediv_neg]
  · rename_i h
    rw [dec_zfdivN, show b.dec = ((b.p - b.n : ℕ) : ℤ) by simp only [Zp.dec]; omega]

@[simp] theorem dec_zcdiv (a b : Zp) : (zcdiv a b).dec = -((-a.dec) / b.dec) := by
  simp [zcdiv]

@[simp] theorem ztoNat_eq (a : Zp) : (ztoNat a : ℤ) = a.dec.toNat := by
  simp only [ztoNat, Zp.dec, Nat.sub_eq]; omega

/-! ## Intervals -/

@[simp] theorem IvP.dec_lo (I : IvP) : I.dec.lo = I.lo.dec := rfl
@[simp] theorem IvP.dec_hi (I : IvP) : I.dec.hi = I.hi.dec := rfl
theorem IvP.dec_eq (I : IvP) : I.dec = ⟨I.lo.dec, I.hi.dec⟩ := rfl
@[simp] theorem dec_encI (I : SrIval) : (encI I).dec = I := by
  cases I; simp [encI, IvP.dec]

theorem sr_ext {I J : SrIval} (h1 : I.lo = J.lo) (h2 : I.hi = J.hi) : I = J := by
  cases I; cases J; simp_all

@[simp] theorem tick_eq : srTick = ((100000000000000 : ℕ) : ℤ) := rfl
@[simp] theorem srFloorDiv_eq (a b : ℤ) : srFloorDiv a b = a / b := rfl
@[simp] theorem srCeilDiv_eq (a b : ℤ) : srCeilDiv a b = -((-a) / b) := rfl

@[simp] theorem dec_ipt (x : Zp) : (ipt x).dec = pt x.dec := rfl
@[simp] theorem dec_iofN (k : ℕ) : (iofN k).dec = ofI (k : ℤ) := by
  apply sr_ext <;> simp [iofN, ofI, IvP.dec]
@[simp] theorem dec_iofQ (a b : Zp) : (iofQ a b).dec = ofQ a.dec b.dec := by
  apply sr_ext <;> simp [iofQ, ofQ, IvP.dec, mul_comm]
@[simp] theorem dec_iofQN (a : Zp) (b : ℕ) : (iofQN a b).dec = ofQ a.dec (b : ℤ) := by
  apply sr_ext <;> simp [iofQN, ofQ, IvP.dec, mul_comm]
@[simp] theorem dec_iaddI (I : IvP) (n : Zp) : (iaddI I n).dec = addI I.dec n.dec := by
  apply sr_ext <;> simp [iaddI, addI, IvP.dec, mul_comm]
@[simp] theorem dec_isubI (n : Zp) (I : IvP) : (isubI n I).dec = Sr2Cap.isub n.dec I.dec := by
  apply sr_ext <;> simp [isubI, Sr2Cap.isub, IvP.dec, mul_comm]
@[simp] theorem dec_idivN (I : IvP) (b : ℕ) : (idivN I b).dec = divN I.dec (b : ℤ) := by
  apply sr_ext <;> simp [idivN, divN, IvP.dec]
@[simp] theorem dec_ineg (I : IvP) : (ineg I).dec = neg I.dec := by
  apply sr_ext <;> simp [ineg, neg, IvP.dec]
@[simp] theorem dec_iadd (I J : IvP) : (iadd I J).dec = add I.dec J.dec := by
  apply sr_ext <;> simp [iadd, add, IvP.dec]
@[simp] theorem dec_isub (I J : IvP) : (isub I J).dec = sub I.dec J.dec := by
  apply sr_ext <;> simp [isub, sub, IvP.dec]
@[simp] theorem dec_ilower (I : IvP) : (ilower I).dec = lower I.dec := rfl
@[simp] theorem dec_iupper (I : IvP) : (iupper I).dec = upper I.dec := rfl
@[simp] theorem dec_imulInt (n : Zp) (I : IvP) : (imulInt n I).dec = mulInt n.dec I.dec := by
  simp only [imulInt, SrIval.mulInt, bsel_eq_ite, znn_eq, decide_eq_true_eq]
  split <;> apply sr_ext <;> simp [IvP.dec]
@[simp] theorem dec_imul (I J : IvP) : (imul I J).dec = SrIval.mul I.dec J.dec := by
  by_cases h : 0 ≤ I.lo.dec ∧ 0 ≤ J.lo.dec
  · have h' : (0 ≤ I.dec.lo ∧ 0 ≤ J.dec.lo) := h
    rw [SrIval.mul, if_pos h']
    simp only [imul, bsel_eq_ite, band_eq, znn_eq, Bool.and_eq_true, decide_eq_true_eq, if_pos h]
    apply sr_ext <;> simp [IvP.dec]
  · have h' : ¬(0 ≤ I.dec.lo ∧ 0 ≤ J.dec.lo) := h
    rw [SrIval.mul, if_neg h']
    simp only [imul, bsel_eq_ite, band_eq, znn_eq, Bool.and_eq_true, decide_eq_true_eq, if_neg h]
    apply sr_ext <;> simp [imulG, IvP.dec]
@[simp] theorem dec_isq (I : IvP) : (isq I).dec = SrIval.sq I.dec := by
  by_cases h1 : 0 ≤ I.lo.dec
  · have h1' : 0 ≤ I.dec.lo := h1
    rw [SrIval.sq, if_pos h1']; simp [isq, bsel_eq_ite, h1]
  · have h1' : ¬ 0 ≤ I.dec.lo := h1
    rw [SrIval.sq, if_neg h1']
    by_cases h2 : I.hi.dec < 0
    · have h2' : I.dec.hi < 0 := h2
      rw [if_pos h2']; simp [isq, bsel_eq_ite, h1, h2]
    · have h2' : ¬ I.dec.hi < 0 := h2
      rw [if_neg h2']; simp only [isq, bsel_eq_ite, znn_eq, zlt_eq, decide_eq_true_eq, h1, h2,
        dec_z0, if_false]
      apply sr_ext <;> simp [IvP.dec]
theorem dec_idiv (I J : IvP) : (idiv I J).map IvP.dec = SrIval.div I.dec J.dec := by
  by_cases h : 0 < J.lo.dec
  · have h' : 0 < J.dec.lo := h
    rw [SrIval.div, if_pos h']
    simp only [idiv, bsel_eq_ite, zpos_eq, decide_eq_true_eq, if_pos h, Option.map_some]
    congr 1; apply sr_ext
    · by_cases h2 : 0 ≤ I.lo.dec <;> simp [IvP.dec, h2, bsel_eq_ite, mul_comm]
    · by_cases h2 : 0 ≤ I.hi.dec <;> simp [IvP.dec, h2, bsel_eq_ite, mul_comm]
  · have h' : ¬ 0 < J.dec.lo := h
    rw [SrIval.div, if_neg h']
    simp [idiv, bsel_eq_ite, h]
theorem ztoNat_eq' (a : Zp) : ztoNat a = a.dec.toNat := by
  have := ztoNat_eq a; omega
theorem klog2_eq (n : ℕ) : klog2 n = Nat.log2 n := by
  unfold klog2
  cases h : band (Nat.ble (Nat.pow 2 (klog2g n)) n) (Nat.blt n (Nat.pow 2 (Nat.add (klog2g n) 1)))
  · exact (show ∀ a b : ℕ, bsel false a b = b from fun _ _ => rfl) _ _
  · simp only [band_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    simp only [bsel]
    have h0 : n ≠ 0 := by
      intro hn; subst hn
      have := Nat.one_le_two_pow (n := klog2g 0)
      simp only [Nat.pow_eq] at h; omega
    exact ((Nat.log2_eq_iff h0).2 ⟨h.1, h.2⟩).symm

theorem sqrt_unique {n a : ℕ} (h1 : a * a ≤ n) (h2 : n < (a + 1) * (a + 1)) : a = Nat.sqrt n := by
  have s1 := Nat.sqrt_le n
  have s2 := Nat.lt_succ_sqrt n
  rcases Nat.lt_trichotomy a (Nat.sqrt n) with h | h | h
  · exfalso
    have : (a + 1) * (a + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_self_le_mul_self h
    omega
  · exact h
  · exfalso
    have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_self_le_mul_self h
    simp only [Nat.succ_eq_add_one] at s2
    omega

theorem ksqrt_eq (n : ℕ) : ksqrt n = Nat.sqrt n := by
  unfold ksqrt
  cases h : band (Nat.ble (Nat.mul (ksqrtg n) (ksqrtg n)) n)
      (Nat.blt n (Nat.mul (Nat.add (ksqrtg n) 1) (Nat.add (ksqrtg n) 1)))
  · exact (show ∀ a b : ℕ, bsel false a b = b from fun _ _ => rfl) _ _
  · simp only [band_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq, Nat.add_eq] at h
    rw [show ∀ a b : ℕ, bsel true a b = a from fun _ _ => rfl]
    exact sqrt_unique h.1 h.2

theorem dec_isqrt (I : IvP) : (isqrt I).map IvP.dec = SrIval.sqrt I.dec := by
  by_cases h : 0 ≤ I.lo.dec ∧ I.lo.dec ≤ I.hi.dec
  · have h' : 0 ≤ I.dec.lo ∧ I.dec.lo ≤ I.dec.hi := h
    rw [SrIval.sqrt, if_pos h']
    simp only [isqrt, bsel_eq_ite, band_eq, znn_eq, zle_eq, Bool.and_eq_true, decide_eq_true_eq,
      if_pos h, Option.map_some, ksqrt_eq]
    rw [ztoNat_eq', ztoNat_eq']
    simp only [IvP.dec, dec_mk, Nat.cast_zero, sub_zero, Nat.mul_eq, Nat.add_eq, Nat.cast_add,
      Nat.cast_one]
    rfl
  · have h' : ¬ (0 ≤ I.dec.lo ∧ I.dec.lo ≤ I.dec.hi) := h
    rw [SrIval.sqrt, if_neg h']
    simp only [isqrt, bsel_eq_ite, band_eq, znn_eq, zle_eq, Bool.and_eq_true, decide_eq_true_eq,
      if_neg h, Option.map_none]
theorem ifoldMaxHi_eq (l : List IvP) (m : Zp) :
    (ifoldMaxHi l m).dec = (l.map IvP.dec).foldl (fun m I => max m I.hi) m.dec := by
  induction l generalizing m with
  | nil => rfl
  | cons I l ih => simp only [ifoldMaxHi] at ih ⊢; rw [ih]; simp
theorem ifoldMinLo_eq (l : List IvP) (m : Zp) :
    (ifoldMinLo l m).dec = (l.map IvP.dec).foldl (fun m I => min m I.lo) m.dec := by
  induction l generalizing m with
  | nil => rfl
  | cons I l ih => simp only [ifoldMinLo] at ih ⊢; rw [ih]; simp
@[simp] theorem dec_iposMaxL (l : List IvP) : (iposMaxL l).dec = posMaxL (l.map IvP.dec) := by
  simp [iposMaxL, posMaxL, ifoldMaxHi_eq]
@[simp] theorem dec_iminLo (a : IvP) (l : List IvP) : (iminLo a l).dec = minLo a.dec (l.map IvP.dec) := by
  simp [iminLo, minLo, ifoldMinLo_eq]
@[simp] theorem dec_ipiHi : ipiHi.dec = Sr2Cap.piHi := by simp [ipiHi, Sr2Cap.piHi]
@[simp] theorem dec_icutI : icutI.dec = cutI := by simp [icutI, cutI]
theorem dec_iinv (y : IvP) : (iinv y).map IvP.dec = inv y.dec := by
  simp [iinv, inv, dec_idiv]

end APSPResearch.Modular.Sr2Cap.CapK
