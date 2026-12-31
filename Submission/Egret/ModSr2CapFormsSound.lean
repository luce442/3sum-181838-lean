/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapFormsSound of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapForms
import Submission.Egret.ModCkKron
import Submission.Egret.ModCkTree
set_option maxHeartbeats 1800000

/-!
# the cap checker (part 4): soundness of the Kronecker coefficient tests (ModSr2CapFormsSound)

For a form `e : E` that is homogeneous of degree `d` and carries its exact bound base
`b1 = e.bnd (fun _ => 1)`, the polynomial `G = e(Σ_v u_v V_v)` (`V` the cone) is written as
`Σ_{f < (d+1)²} gq d G f · monoQ u d f`, where position `f = a(d+1) + b` stands for the monomial
`u0^a u1^b u2^(d−a−b)` (`gq = 0` at invalid positions `a + b > d`).

* `kNum_digits`: the base-`2^W` digits of `kNum` are exactly `gq d G f + 2^(W−1)`.
* `nonnegAt_sound`: `nonnegAt e d C = true` ⇒ `0 ≤ e(z(u))` for all `u ≥ 0`.
* `ratioHull_sound`: `ratioHull num den d C = some I` ⇒ for `u ≥ 0`, `u ≠ 0`:
  `0 < den(z(u))` and `I.mem (num(z(u)) / den(z(u)))`.
* `rowB_sound`: the same for a whole group.

Here `z(u)_k = Σ_v u_v V_{v,k}` is `Ck.zr u C.toCk`.
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open MvPolynomial Finset Ck SrIval

/-- The cone as a `Ck.Cone` (`V v k`, vertex `v`, coordinate `k`). -/
def Cone3.toCk (C : Cone3) : Ck.Cone := fun v k => (C.vert v).get k

/-- The point `z(u)` of the cone. -/
noncomputable def Cone3.zpt (C : Cone3) (u : ℕ → ℝ) : ℕ → ℝ := Ck.zr u C.toCk

/-- The form `e` on the cone, as a polynomial in `u0, u1, u2`. -/
noncomputable def Cone3.poly (C : Cone3) (e : E) : P3 := e.eval (sig C.toCk)

/-! ## §A. Expansion in the positions `f = a(d+1) + b` -/

noncomputable def alphaQ (d f : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (f / (d + 1)) + Finsupp.single 1 (f % (d + 1)) +
    Finsupp.single 2 (d - f / (d + 1) - f % (d + 1))

/-- The coefficient at position `f` (zero at invalid positions). -/
noncomputable def gq (d : ℕ) (G : P3) (f : ℕ) : ℤ :=
  if f / (d + 1) + f % (d + 1) ≤ d then G.coeff (alphaQ d f) else 0

/-- The monomial at position `f`. -/
def monoQ {R : Type*} [CommRing R] (x : Fin 3 → R) (d f : ℕ) : R :=
  x 0 ^ (f / (d + 1)) * x 1 ^ (f % (d + 1)) * x 2 ^ (d - f / (d + 1) - f % (d + 1))

theorem key_div (d a b : ℕ) (hb : b ≤ d) : ((d + 1) * a + b) / (d + 1) = a := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

theorem key_mod (d a b : ℕ) (hb : b ≤ d) : ((d + 1) * a + b) % (d + 1) = b := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem key_lt (d a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) : (d + 1) * a + b < (d + 1) * (d + 1) := by
  have : (d + 1) * a ≤ (d + 1) * d := Nat.mul_le_mul_left _ ha
  have e : (d + 1) * (d + 1) = (d + 1) * d + d + 1 := by ring
  omega

theorem eq_alphaQ {d : ℕ} {α : Fin 3 →₀ ℕ} (hα : α 0 + α 1 + α 2 = d) :
    α = alphaQ d ((d + 1) * α 0 + α 1) := by
  have e0 := key_div d (α 0) (α 1) (by omega)
  have e1 := key_mod d (α 0) (α 1) (by omega)
  ext i
  fin_cases i <;> simp [alphaQ, e0, e1] <;> omega

theorem valid_key {d : ℕ} {f : ℕ} (hf : f / (d + 1) + f % (d + 1) ≤ d) :
    (d + 1) * (alphaQ d f) 0 + (alphaQ d f) 1 = f := by
  simp only [alphaQ, Finsupp.add_apply, Finsupp.single_apply]
  simp
  exact Nat.div_add_mod f (d + 1)

theorem eval₂_expand {R : Type*} [CommRing R] (x : Fin 3 → R) (d : ℕ) (G : P3)
    (hG : G.IsHomogeneous d) :
    eval₂ (Int.castRingHom R) x G =
      ∑ f ∈ range ((d + 1) * (d + 1)), (gq d G f : R) * monoQ x d f := by
  classical
  rw [eval₂_eq']
  have hdeg : ∀ α ∈ G.support, α 0 + α 1 + α 2 = d := by
    intro α hα
    have := hG (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hprod : ∀ α ∈ G.support,
      (Int.castRingHom R) (G.coeff α) * ∏ i, x i ^ α i =
        ((G.coeff α : ℤ) : R) * monoQ x d ((d + 1) * α 0 + α 1) := by
    intro α hα
    have h := hdeg α hα
    have e0 := key_div d (α 0) (α 1) (by omega)
    have e1 := key_mod d (α 0) (α 1) (by omega)
    rw [Fin.prod_univ_three]
    unfold monoQ
    rw [e0, e1, show d - α 0 - α 1 = α 2 by omega, eq_intCast]
  rw [Finset.sum_congr rfl hprod]
  have hmaps : ∀ α ∈ G.support,
      (fun α : Fin 3 →₀ ℕ => (d + 1) * α 0 + α 1) α ∈ range ((d + 1) * (d + 1)) := by
    intro α hα; have := hdeg α hα; simp only [mem_range]
    exact key_lt d _ _ (by omega) (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro f _
  have key : ∀ α ∈ G.support, (d + 1) * α 0 + α 1 = f →
      α = alphaQ d f ∧ f / (d + 1) + f % (d + 1) ≤ d := by
    intro α hα hφ
    have h := hdeg α hα
    subst hφ
    refine ⟨eq_alphaQ h, ?_⟩
    rw [key_div d _ _ (by omega), key_mod d _ _ (by omega)]
    omega
  rw [Finset.sum_congr rfl (fun α hα => by
    rw [(Finset.mem_filter.mp hα).2])]
  rw [← Finset.sum_mul]
  congr 1
  by_cases hc : f / (d + 1) + f % (d + 1) ≤ d
  · rw [Finset.sum_eq_single (alphaQ d f)]
    · simp only [gq, if_pos hc]
    · intro b hb hne
      simp only [mem_filter] at hb
      exact absurd (key b hb.1 hb.2).1 hne
    · intro hn
      by_cases h0 : G.coeff (alphaQ d f) = 0
      · simp [h0]
      · exfalso; apply hn
        simp only [mem_filter, mem_support_iff]
        exact ⟨h0, valid_key hc⟩
  · have : (G.support.filter fun α : Fin 3 →₀ ℕ => (d + 1) * α 0 + α 1 = f) = ∅ := by
      ext α; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact absurd (key α h1 h2).2 hc
      · intro h; simp at h
    rw [this]; simp [gq, hc]

theorem gq_invalid {d : ℕ} (G : P3) {f : ℕ} (hf : ¬ f / (d + 1) + f % (d + 1) ≤ d) :
    gq d G f = 0 := by simp [gq, hf]

/-! ## §B. Digits -/

theorem digit_Sdig (W n : ℕ) (y : ℕ → ℕ) (hy : ∀ f, y f < 2 ^ W) (f : ℕ) (hf : f < n) :
    digit W (2 ^ W - 1) (Sdig W y n) f = y f := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e1 : digit W (2 ^ W - 1) (Sdig W y n) f = (Sdig W y n >>> (W * f)) &&& (2 ^ W - 1) := rfl
  rw [e1, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < W
  · rw [testBit_Sdig W y hy n f j hf hj]; simp [hj]
  · have : (y f).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hy f) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

/-! ## §C. The bound base and `kNum` -/

theorem bnd_le_homog (m : ℕ) (v : ℕ → ℕ) (hv : ∀ i, v i ≤ m) :
    ∀ (e : E) (d : ℕ), e.hdeg = some d → e.bnd v ≤ e.bnd (fun _ => 1) * m ^ d := by
  intro e
  induction e with
  | var i => intro d h; simp [E.hdeg] at h; subst h; simp [E.bnd, hv i]
  | const c => intro d h; simp [E.hdeg] at h; subst h; simp [E.bnd]
  | add a b iha ihb =>
    intro d h
    simp only [E.hdeg] at h
    rcases ha : a.hdeg with _ | x <;> rcases hb : b.hdeg with _ | y <;> simp [ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [E.bnd]; rw [add_mul]; exact Nat.add_le_add (iha _ ha) (ihb _ hb)
  | sub a b iha ihb =>
    intro d h
    simp only [E.hdeg] at h
    rcases ha : a.hdeg with _ | x <;> rcases hb : b.hdeg with _ | y <;> simp [ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [E.bnd]; rw [add_mul]; exact Nat.add_le_add (iha _ ha) (ihb _ hb)
  | mul a b iha ihb =>
    intro d h
    simp only [E.hdeg] at h
    rcases ha : a.hdeg with _ | x <;> rcases hb : b.hdeg with _ | y <;> simp [ha, hb] at h
    subst h
    simp only [E.bnd]
    calc a.bnd v * b.bnd v ≤ (a.bnd (fun _ => 1) * m ^ x) * (b.bnd (fun _ => 1) * m ^ y) :=
          Nat.mul_le_mul (iha _ ha) (ihb _ hb)
      _ = a.bnd (fun _ => 1) * b.bnd (fun _ => 1) * m ^ (x + y) := by ring

theorem colSum_le_maxCol (C : Cone3) (k : ℕ) : C.colSum k ≤ C.maxCol := by
  rcases k with _ | _ | k
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem toCk_colSum (C : Cone3) (k : ℕ) :
    C.toCk 0 k + C.toCk 1 k + C.toCk 2 k = C.colSum k := rfl

/-- Well-formedness of a form with its bound base, for degree `d`. -/
def FTok (e : FT) (d : ℕ) : Prop := e.1.hdeg = some d ∧ e.2 = e.1.bnd (fun _ => 1)

theorem kNum_W_pos (e : FT) (d : ℕ) (C : Cone3) : 1 ≤ (kNum e d C).1 := by
  simp only [kNum]; omega

/-- The digits of `kNum`: coefficient plus `2^(W−1)`. -/
theorem kNum_digits (e : FT) (d : ℕ) (C : Cone3) (he : FTok e d) :
    ∀ f < (d + 1) * (d + 1),
      ((digit (kNum e d C).1 (2 ^ (kNum e d C).1 - 1) (kNum e d C).2 f : ℕ) : ℤ) =
        gq d (C.poly e.1) f + 2 ^ ((kNum e d C).1 - 1) := by
  obtain ⟨hd, hb⟩ := he
  set G := C.poly e.1 with hGdef
  set W := Nat.log2 (e.2 * C.maxCol ^ d) + 2 with hW
  have hkW : (kNum e d C).1 = W := rfl
  have hl : l1 G < 2 ^ (W - 1) := by
    have h1 := eval_l1_le (sig C.toCk) (fun k => C.colSum k)
      (fun k => (l1_sig_le C.toCk k).trans (le_of_eq (toCk_colSum C k))) e.1
    have h2 := bnd_le_homog C.maxCol (fun k => C.colSum k) (colSum_le_maxCol C) e.1 d hd
    have h3 : e.2 * C.maxCol ^ d < 2 ^ (Nat.log2 (e.2 * C.maxCol ^ d) + 1) := Nat.lt_log2_self
    have : W - 1 = Nat.log2 (e.2 * C.maxCol ^ d) + 1 := by omega
    rw [this, ← hb] at *
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hG := eval_homog (sig C.toCk) (sig_homog C.toCk) e.1 d hd
  have hlt : ∀ f, |gq d G f| < 2 ^ (W - 1) := by
    intro f
    have h0 : (gq d G f).natAbs ≤ l1 G := by
      unfold gq
      split_ifs
      · by_cases h : G.coeff (alphaQ d f) = 0
        · simp [h]
        · exact Finset.single_le_sum (f := fun m => (G.coeff m).natAbs)
            (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr h)
      · simp
    have h2 : (gq d G f).natAbs < 2 ^ (W - 1) := lt_of_le_of_lt h0 hl
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hy0 : ∀ f, 0 ≤ gq d G f + 2 ^ (W - 1) := by
    intro f; have := hlt f; rw [abs_lt] at this; linarith [this.1]
  let y : ℕ → ℕ := fun f => (gq d G f + 2 ^ (W - 1)).toNat
  have hy : ∀ f, (y f : ℤ) = gq d G f + 2 ^ (W - 1) := fun f => Int.toNat_of_nonneg (hy0 f)
  have hyW : ∀ f, y f < 2 ^ W := by
    intro f
    have := hlt f; rw [abs_lt] at this
    have h3 : (y f : ℤ) < 2 ^ W := by
      rw [hy]
      have : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
        rw [← pow_succ']; congr 1
      rw [this]; linarith [this]
    exact_mod_cast h3
  -- the Kronecker evaluation
  set K := 2 ^ W with hK
  let x : Fin 3 → ℤ := ![(K : ℤ) ^ (d + 1), (K : ℤ), 1]
  have hev : e.1.evalZ (C.kpt K d) = eval₂ (Int.castRingHom ℤ) x G := by
    have := eval_ringHom (eval₂Hom (Int.castRingHom ℤ) x) (sig C.toCk) e.1
    simp only [coe_eval₂Hom] at this
    rw [hGdef, Cone3.poly, this, E.eval_int]
    congr 1
    funext k
    simp [sig, Cone3.kpt, x, Cone3.toCk, Cone3.vert]
  have hmono : ∀ f ∈ range ((d + 1) * (d + 1)), (gq d G f : ℤ) * monoQ x d f =
      gq d G f * 2 ^ (W * f) := by
    intro f _
    by_cases hc : f / (d + 1) + f % (d + 1) ≤ d
    · congr 1
      simp only [monoQ, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one, hK]
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have := Nat.div_add_mod f (d + 1)
      calc _ = W * ((d + 1) * (f / (d + 1)) + f % (d + 1)) := by ring
        _ = W * f := by rw [this]
    · simp [gq_invalid G hc]
  have hsum : e.1.evalZ (C.kpt K d) + (biasN W ((d + 1) * (d + 1)) : ℤ) =
      (Sdig W y ((d + 1) * (d + 1)) : ℤ) := by
    rw [hev, eval₂_expand x d G hG]
    simp only [Int.cast_id]
    rw [Finset.sum_congr rfl hmono, biasN_eq W _ (by omega)]
    unfold Sdig
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    rw [hy]; ring
  have hM : (kNum e d C).2 = Sdig W y ((d + 1) * (d + 1)) := by
    show (e.1.evalZ (C.kpt K d) + (biasN W ((d + 1) * (d + 1)) : ℤ)).toNat = _
    rw [hsum]; exact Int.toNat_natCast _
  intro f hf
  rw [hkW, hM, digit_Sdig W _ y hyW f hf, hy]

/-! ## §D. Values on the cone -/

theorem eval_expand (C : Cone3) (e : E) (d : ℕ) (hd : e.hdeg = some d) (u : ℕ → ℝ) :
    e.eval (C.zpt u) = ∑ f ∈ range ((d + 1) * (d + 1)),
      (gq d (C.poly e) f : ℝ) * monoQ (fun j : Fin 3 => u j) d f := by
  have hG := eval_homog (sig C.toCk) (sig_homog C.toCk) e d hd
  have hmap := eval_ringHom (aeval (fun j : Fin 3 => u j)).toRingHom (sig C.toCk) e
  have hz : ∀ k, (aeval (fun j : Fin 3 => u j)) (sig C.toCk k) = C.zpt u k := by
    intro k; simp [sig, Cone3.zpt, zr]; ring
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hz] at hmap
  have hz' : (fun k => C.zpt u k) = C.zpt u := rfl
  rw [hz'] at hmap
  rw [← hmap, aeval_def, algebraMap_int_eq]
  exact eval₂_expand _ d _ hG

theorem monoQ_nonneg (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (d f : ℕ) :
    0 ≤ monoQ (fun j : Fin 3 => u j) d f := by
  unfold monoQ
  exact mul_nonneg (mul_nonneg (pow_nonneg (hu _) _) (pow_nonneg (hu _) _)) (pow_nonneg (hu _) _)

/-- For `u ≥ 0`, `u ≠ 0`, some valid position carries a positive monomial. -/
theorem exists_mono_pos (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)
    (d : ℕ) : ∃ f < (d + 1) * (d + 1), f / (d + 1) + f % (d + 1) ≤ d ∧
      0 < monoQ (fun j : Fin 3 => u j) d f := by
  rcases hu0 with h | h | h
  · refine ⟨(d + 1) * d + 0, key_lt d d 0 le_rfl (Nat.zero_le _), ?_, ?_⟩
    · rw [key_div d d 0 (Nat.zero_le _), key_mod d d 0 (Nat.zero_le _)]; omega
    · simp only [monoQ, key_div d d 0 (Nat.zero_le _), key_mod d d 0 (Nat.zero_le _)]
      have : 0 < u 0 := lt_of_le_of_ne (hu 0) (Ne.symm h)
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact pow_pos (by simpa using this) _
  · refine ⟨(d + 1) * 0 + d, key_lt d 0 d (Nat.zero_le _) le_rfl, ?_, ?_⟩
    · rw [key_div d 0 d le_rfl, key_mod d 0 d le_rfl]; omega
    · simp only [monoQ, key_div d 0 d le_rfl, key_mod d 0 d le_rfl]
      have : 0 < u 1 := lt_of_le_of_ne (hu 1) (Ne.symm h)
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one]
      exact pow_pos (by simpa using this) _
  · refine ⟨(d + 1) * 0 + 0, key_lt d 0 0 (Nat.zero_le _) (Nat.zero_le _), ?_, ?_⟩
    · rw [key_div d 0 0 (Nat.zero_le _), key_mod d 0 0 (Nat.zero_le _)]; omega
    · simp only [monoQ, key_div d 0 0 (Nat.zero_le _), key_mod d 0 0 (Nat.zero_le _)]
      have : 0 < u 2 := lt_of_le_of_ne (hu 2) (Ne.symm h)
      simp only [Nat.sub_zero, pow_zero, one_mul]
      exact pow_pos (by simpa using this) _

theorem mem_validPos {d f : ℕ} : f ∈ validPos d ↔ f < (d + 1) * (d + 1) ∧ f / (d + 1) + f % (d + 1) ≤ d := by
  simp [validPos, List.mem_filter, List.mem_range]

/-! ## §E. `nonnegAt` -/

theorem nonnegAt_coeff (e : FT) (d : ℕ) (C : Cone3) (he : FTok e d) (h : nonnegAt e d C = true) :
    ∀ f, 0 ≤ gq d (C.poly e.1) f := by
  intro f
  by_cases hc : f / (d + 1) + f % (d + 1) ≤ d
  · by_cases hf : f < (d + 1) * (d + 1)
    · have hm : f ∈ validPos d := mem_validPos.mpr ⟨hf, hc⟩
      unfold nonnegAt at h
      have h1 := List.all_eq_true.mp h f hm
      simp only [Nat.ble_eq] at h1
      have h2 := kNum_digits e d C he f hf
      have h3 : ((2 ^ ((kNum e d C).1 - 1) : ℕ) : ℤ) ≤
          ((digit (kNum e d C).1 (2 ^ (kNum e d C).1 - 1) (kNum e d C).2 f : ℕ) : ℤ) := by
        exact_mod_cast h1
      push_cast at h3
      linarith
    · exfalso; apply hf
      have h1 := Nat.div_add_mod f (d + 1)
      have h2 := key_lt d (f / (d + 1)) (f % (d + 1)) (le_trans (Nat.le_add_right _ _) hc)
        (le_trans (Nat.le_add_left _ _) hc)
      omega
  · simp [gq_invalid _ hc]

/-- `nonnegAt e d C = true` certifies `0 ≤ e(z(u))` for every `u ≥ 0`. -/
theorem nonnegAt_sound (e : FT) (d : ℕ) (C : Cone3) (he : FTok e d) (h : nonnegAt e d C = true)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 ≤ e.1.eval (C.zpt u) := by
  rw [eval_expand C e.1 d he.1 u]
  apply Finset.sum_nonneg; intro f _
  exact mul_nonneg (by exact_mod_cast nonnegAt_coeff e d C he h f) (monoQ_nonneg u hu d f)

/-! ## §F. `ratTick` and `hullList` -/

theorem ratTick_sound (hx hy x y : ℕ) (h : hy < y) :
    ((ratTick hx hy x y).1 : ℝ) ≤ (srTick : ℝ) * ((x : ℝ) - hx) / ((y : ℝ) - hy) ∧
    (srTick : ℝ) * ((x : ℝ) - hx) / ((y : ℝ) - hy) ≤ ((ratTick hx hy x y).2 : ℝ) := by
  have hb : 0 < y - hy := by omega
  have hbR : (0 : ℝ) < (y : ℝ) - hy := by
    have : (hy : ℝ) < y := by exact_mod_cast h
    linarith
  have hcast : ((y - hy : ℕ) : ℝ) = (y : ℝ) - hy := by push_cast [Nat.cast_sub h.le]; ring
  -- floor and ceiling of n / b
  have fl : ∀ n b : ℕ, 0 < b → ((n / b : ℕ) : ℝ) ≤ (n : ℝ) / b := fun n b _ => Nat.cast_div_le
  have ce : ∀ n b : ℕ, 0 < b → (n : ℝ) / b ≤ (((n + (b - 1)) / b : ℕ) : ℝ) := by
    intro n b hb
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hbR]
    have h1 := Nat.div_add_mod (n + (b - 1)) b
    have h2 := Nat.mod_lt (n + (b - 1)) hb
    have h3 : n ≤ (n + (b - 1)) / b * b := by
      generalize (n + (b - 1)) / b = q at h1
      generalize (n + (b - 1)) % b = r at h1 h2
      have : b * q = q * b := Nat.mul_comm b q
      omega
    exact_mod_cast h3
  have T : (srTick : ℝ) = (100000000000000 : ℕ) := by norm_num [srTick]
  unfold ratTick
  have hdv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  simp only [Nat.sub_eq, Nat.mul_eq, Nat.add_eq, hdv]
  by_cases hxx : hx ≤ x
  · have hb' : Nat.ble hx x = true := Nat.ble_eq.mpr hxx
    simp only [hb', ite_true, Int.ofNat_eq_natCast, Int.cast_natCast]
    have hxc : ((x - hx : ℕ) : ℝ) = (x : ℝ) - hx := by push_cast [Nat.cast_sub hxx]; ring
    have ev : (srTick : ℝ) * ((x : ℝ) - hx) / ((y : ℝ) - hy) =
        ((100000000000000 * (x - hx) : ℕ) : ℝ) / ((y - hy : ℕ) : ℝ) := by
      rw [hcast, T]; push_cast [Nat.cast_sub hxx]; ring
    rw [ev]
    exact ⟨fl _ _ hb, ce _ _ hb⟩
  · have hb' : Nat.ble hx x = false :=
      Bool.eq_false_iff.mpr (fun h' => hxx (Nat.ble_eq.mp h'))
    simp only [hb', Bool.false_eq_true, ite_false, Int.cast_negOfNat]
    have hxx' : x ≤ hx := by omega
    have ev : (srTick : ℝ) * ((x : ℝ) - hx) / ((y : ℝ) - hy) =
        -(((100000000000000 * (hx - x) : ℕ) : ℝ) / ((y - hy : ℕ) : ℝ)) := by
      rw [hcast, T]; push_cast [Nat.cast_sub hxx']; ring
    rw [ev]
    have a1 := fl (100000000000000 * (hx - x)) (y - hy) hb
    have a2 := ce (100000000000000 * (hx - x)) (y - hy) hb
    constructor <;> linarith

theorem hullList_spec (Wn Wd mn md hn hd Mn Md : ℕ) :
    ∀ (fs : List ℕ) (lo hi : ℤ), hullList Wn Wd mn md hn hd Mn Md fs = some (lo, hi) →
      ∀ f ∈ fs, hd < digit Wd md Md f ∧
        lo ≤ (ratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).1 ∧
        (ratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2 ≤ hi := by
  intro fs
  induction fs with
  | nil => intro lo hi h; simp [hullList] at h
  | cons g gs ih =>
    intro lo hi h f hf
    simp only [hullList] at h
    by_cases hg : Nat.blt hd (digit Wd md Md g) = true
    · rw [if_pos hg] at h
      have hlt : hd < digit Wd md Md g := Nat.blt_eq.mp hg
      cases gs with
      | nil =>
        simp only [Option.some.injEq] at h
        simp only [List.mem_singleton] at hf; subst hf
        rw [h]; exact ⟨hlt, le_rfl, le_rfl⟩
      | cons g' gs' =>
        simp only at h
        rcases hr : hullList Wn Wd mn md hn hd Mn Md (g' :: gs') with _ | ⟨lo', hi'⟩
        · rw [hr] at h; cases h
        · rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact ⟨hlt, min_le_left _ _, le_max_left _ _⟩
          · obtain ⟨a, b, c⟩ := ih lo' hi' hr f hf'
            exact ⟨a, (min_le_right _ _).trans b, c.trans (le_max_right _ _)⟩
    · rw [if_neg hg] at h; cases h

/-! ## §G. `ratioHull` -/

/-- `ratioHull num den d C = some I` certifies, for every `u ≥ 0` with `u ≠ 0`, that
`den(z(u)) > 0` and `I.mem (num(z(u)) / den(z(u)))`. -/
theorem ratioHull_sound (num den : FT) (d : ℕ) (C : Cone3) (I : SrIval)
    (hn : FTok num d) (hd : FTok den d) (h : ratioHull num den d C = some I)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) :
    0 < den.1.eval (C.zpt u) ∧ I.mem (num.1.eval (C.zpt u) / den.1.eval (C.zpt u)) := by
  unfold ratioHull at h
  rcases hk : kNum num d C with ⟨Wn, Mn⟩
  rcases hk' : kNum den d C with ⟨Wd, Md⟩
  rw [hk, hk'] at h
  simp only at h
  rcases hh : hullList Wn Wd (2 ^ Wn - 1) (2 ^ Wd - 1) (2 ^ (Wn - 1)) (2 ^ (Wd - 1)) Mn Md
    (validPos d) with _ | ⟨lo, hi⟩
  · rw [hh] at h; cases h
  rw [hh] at h
  simp only [Option.some.injEq] at h
  subst h
  have hsp := hullList_spec _ _ _ _ _ _ _ _ _ lo hi hh
  have dn := kNum_digits num d C hn
  have dd := kNum_digits den d C hd
  rw [hk] at dn; rw [hk'] at dd
  simp only at dn dd
  set gn := gq d (C.poly num.1)
  set gd := gq d (C.poly den.1)
  -- per position: `lo·gd ≤ T·gn ≤ hi·gd` and `gd ≥ 0`, `gd > 0` on valid positions
  have pos : ∀ f < (d + 1) * (d + 1), f / (d + 1) + f % (d + 1) ≤ d →
      0 < (gd f : ℝ) ∧ (lo : ℝ) * gd f ≤ (srTick : ℝ) * gn f ∧
        (srTick : ℝ) * gn f ≤ (hi : ℝ) * gd f := by
    intro f hf hc
    obtain ⟨h1, h2, h3⟩ := hsp f (mem_validPos.mpr ⟨hf, hc⟩)
    have ed := dd f hf
    have en := dn f hf
    have hgd : (gd f : ℝ) = (digit Wd (2 ^ Wd - 1) Md f : ℝ) - ((2 ^ (Wd - 1) : ℕ) : ℝ) := by
      have : (gd f : ℤ) = (digit Wd (2 ^ Wd - 1) Md f : ℤ) - ((2 ^ (Wd - 1) : ℕ) : ℤ) := by
        rw [ed]; push_cast; ring
      exact_mod_cast this
    have hgn : (gn f : ℝ) = (digit Wn (2 ^ Wn - 1) Mn f : ℝ) - ((2 ^ (Wn - 1) : ℕ) : ℝ) := by
      have : (gn f : ℤ) = (digit Wn (2 ^ Wn - 1) Mn f : ℤ) - ((2 ^ (Wn - 1) : ℕ) : ℤ) := by
        rw [en]; push_cast; ring
      exact_mod_cast this
    obtain ⟨r1, r2⟩ := ratTick_sound (2 ^ (Wn - 1)) (2 ^ (Wd - 1)) (digit Wn (2 ^ Wn - 1) Mn f)
      (digit Wd (2 ^ Wd - 1) Md f) h1
    have hgdpos : 0 < (gd f : ℝ) := by
      rw [hgd]; have : ((2 ^ (Wd - 1) : ℕ) : ℝ) < (digit Wd (2 ^ Wd - 1) Md f : ℝ) := by
        exact_mod_cast h1
      linarith
    rw [← hgd, ← hgn] at r1 r2
    have l2 : (lo : ℝ) ≤ _ := le_trans (by exact_mod_cast h2) r1
    have l3 : _ ≤ (hi : ℝ) := le_trans r2 (by exact_mod_cast h3)
    rw [le_div_iff₀ hgdpos] at l2
    rw [div_le_iff₀ hgdpos] at l3
    exact ⟨hgdpos, by linarith, by linarith⟩
  have all : ∀ f ∈ range ((d + 1) * (d + 1)),
      0 ≤ (gd f : ℝ) ∧ (lo : ℝ) * gd f ≤ (srTick : ℝ) * gn f ∧
        (srTick : ℝ) * gn f ≤ (hi : ℝ) * gd f := by
    intro f hf
    rw [mem_range] at hf
    by_cases hc : f / (d + 1) + f % (d + 1) ≤ d
    · obtain ⟨a, b, c⟩ := pos f hf hc; exact ⟨a.le, b, c⟩
    · simp [gn, gd, gq_invalid _ hc]
  rw [eval_expand C num.1 d hn.1 u, eval_expand C den.1 d hd.1 u]
  set m := fun f => monoQ (fun j : Fin 3 => u j) d f
  have hm := monoQ_nonneg u hu d
  have hD : 0 < ∑ f ∈ range ((d + 1) * (d + 1)), (gd f : ℝ) * m f := by
    obtain ⟨f0, hf0, hc0, hp0⟩ := exists_mono_pos u hu hu0 d
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun f => (gd f : ℝ) * m f)
      (fun f hf => mul_nonneg (all f hf).1 (hm f)) (mem_range.mpr hf0))
    exact mul_pos (pos f0 hf0 hc0).1 hp0
  refine ⟨hD, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hD, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro f hf
    have := (all f hf).2.1
    have := hm f
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro f hf
    have := (all f hf).2.2
    have := hm f
    nlinarith

/-! ## §H. Groups -/

/-- A group is well formed for its degree. -/
def GroupOK (g : ℕ × List FT) : Prop := ∀ e ∈ g.2, FTok e g.1

theorem groupsWF_ok (gs : List (ℕ × List FT)) (h : groupsWF gs = true) : ∀ g ∈ gs, GroupOK g := by
  intro g hg e he
  simp only [groupsWF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨a, b⟩ := h.2 g hg e he
  exact ⟨a, b.symm⟩

/-- `rowB C (d, den :: vals) = some Is`: `Is` lists, value by value, enclosures of
`val(z(u)) / den(z(u))` (and `den(z(u)) > 0`) for every `u ≥ 0`, `u ≠ 0`. -/
theorem rowB_sound (C : Cone3) (d : ℕ) (den : FT) (vals : List FT) (Is : List SrIval)
    (hg : GroupOK (d, den :: vals)) (h : rowB C (d, den :: vals) = some Is)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) :
    List.Forall₂ (fun v I => 0 < den.1.eval (C.zpt u) ∧
      I.mem (v.1.eval (C.zpt u) / den.1.eval (C.zpt u))) vals Is := by
  simp only [rowB] at h
  have hden : FTok den d := hg den (List.mem_cons_self ..)
  have hv : ∀ v ∈ vals, FTok v d := fun v hv => hg v (List.mem_cons_of_mem _ hv)
  clear hg
  induction vals generalizing Is with
  | nil => simp at h; subst h; exact List.Forall₂.nil
  | cons v vs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    rcases hr : ratioHull v den d C with _ | I
    · simp [hr] at h
    rcases hrs : vs.mapM (fun v => ratioHull v den d C) with _ | Is'
    · simp [hr, hrs] at h
    simp [hr, hrs] at h
    subst h
    exact List.Forall₂.cons
      (ratioHull_sound v den d C I (hv v (List.mem_cons_self ..)) hden hr u hu hu0)
      (ih Is' hrs (fun w hw => hv w (List.mem_cons_of_mem _ hw)))

/-- The denominator (first form) of a group at `z(u)`. -/
noncomputable def gDen (g : ℕ × List FT) (C : Cone3) (u : ℕ → ℝ) : ℝ :=
  (g.2.getD 0 (E.const 0, 0)).1.eval (C.zpt u)

/-- The `k`-th value of a group over its denominator, at `z(u)`. -/
noncomputable def gRat (g : ℕ × List FT) (C : Cone3) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (g.2.getD (k + 1) (E.const 0, 0)).1.eval (C.zpt u) / gDen g C u

theorem rowB_get (C : Cone3) (g : ℕ × List FT) (Is : List SrIval) (hg : GroupOK g)
    (h : rowB C g = some Is) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) (k : ℕ) (hk : k < Is.length) :
    0 < gDen g C u ∧ Is[k].mem (gRat g C u k) := by
  obtain ⟨d, l⟩ := g
  rcases l with _ | ⟨den, vals⟩
  · simp [rowB] at h
  have hf := rowB_sound C d den vals Is hg h u hu hu0
  have hlen := hf.length_eq
  have hk' : k < vals.length := hlen ▸ hk
  have := (List.forall₂_iff_get.mp hf).2 k hk' hk
  simp only [List.get_eq_getElem] at this
  simp only [gDen, gRat, List.getD_cons_zero, List.getD_cons_succ, List.getD_eq_getElem _ _ hk']
  exact this

/-- What a box certifies on the cone (`u ≥ 0`, `u ≠ 0`), with `r i k` the `k`-th ratio of group
`i` of `gs` (see `formGroups` for the forms):
* all eight denominators are positive;
* `C` is a point interval with `−r 0 0 · T ≤ C.lo` (i.e. `slack/den + C ≥ 0`);
* `B0..B2 = r 1 0..2`; `s0, s1, s2, e, t0, t1, t2, X = r 2 0..7`; `hd0..hd2 = r 3 0..2`;
  `L = r 4 0`; `h = r 5 0`;
* `pd0 = r 3 3 − r 7 0 · r 3 0`, `pd1 = r 3 4 − r 7 0 · r 3 1`, `pd2 = −r 3 3 − r 7 0 · r 3 2`;
  `R = r 6 0 − (r 7 0)² · r 5 0` (all as `.mem`);
* the numerical side conditions of `boxAt`. -/
structure BoxSem (gs : List (ℕ × List FT)) (C : Cone3) (u : ℕ → ℝ) (B : Box) : Prop where
  den_pos : ∀ i < 8, 0 < gDen (gs.getD i (0, [])) C u
  C_pt : B.C.lo = B.C.hi
  C_ge : -(gRat (gs.getD 0 (0, [])) C u 0) * (srTick : ℝ) ≤ B.C.lo
  B0 : B.B0.mem (gRat (gs.getD 1 (0, [])) C u 0)
  B1 : B.B1.mem (gRat (gs.getD 1 (0, [])) C u 1)
  B2 : B.B2.mem (gRat (gs.getD 1 (0, [])) C u 2)
  s0 : B.s0.mem (gRat (gs.getD 2 (0, [])) C u 0)
  s1 : B.s1.mem (gRat (gs.getD 2 (0, [])) C u 1)
  s2 : B.s2.mem (gRat (gs.getD 2 (0, [])) C u 2)
  e : B.e.mem (gRat (gs.getD 2 (0, [])) C u 3)
  t0 : B.t0.mem (gRat (gs.getD 2 (0, [])) C u 4)
  t1 : B.t1.mem (gRat (gs.getD 2 (0, [])) C u 5)
  t2 : B.t2.mem (gRat (gs.getD 2 (0, [])) C u 6)
  X : B.X.mem (gRat (gs.getD 2 (0, [])) C u 7)
  hd0 : B.hd0.mem (gRat (gs.getD 3 (0, [])) C u 0)
  hd1 : B.hd1.mem (gRat (gs.getD 3 (0, [])) C u 1)
  hd2 : B.hd2.mem (gRat (gs.getD 3 (0, [])) C u 2)
  L : B.L.mem (gRat (gs.getD 4 (0, [])) C u 0)
  h : B.h.mem (gRat (gs.getD 5 (0, [])) C u 0)
  pd0 : B.pd0.mem (gRat (gs.getD 3 (0, [])) C u 3 -
    gRat (gs.getD 7 (0, [])) C u 0 * gRat (gs.getD 3 (0, [])) C u 0)
  pd1 : B.pd1.mem (gRat (gs.getD 3 (0, [])) C u 4 -
    gRat (gs.getD 7 (0, [])) C u 0 * gRat (gs.getD 3 (0, [])) C u 1)
  pd2 : B.pd2.mem (-gRat (gs.getD 3 (0, [])) C u 3 -
    gRat (gs.getD 7 (0, [])) C u 0 * gRat (gs.getD 3 (0, [])) C u 2)
  R : B.R.mem (gRat (gs.getD 6 (0, [])) C u 0 -
    gRat (gs.getD 7 (0, [])) C u 0 ^ 2 * gRat (gs.getD 5 (0, [])) C u 0)
  pos : 0 < B.C.lo ∧ 0 < B.e.lo ∧ 0 < B.L.lo ∧ 0 < B.h.lo ∧ 0 < B.R.lo ∧
    0 < B.B0.lo ∧ 0 < B.B1.lo ∧ 0 < B.B2.lo
  S_pt : B.s1.lo = srTick ∧ B.s1.hi = srTick
  e_lt : B.e.hi < min B.s0.lo (min B.s1.lo B.s2.lo)

/-- `boxAt gs C = some B` (with well-formed groups) certifies `BoxSem gs C u B` at every
`u ≥ 0`, `u ≠ 0`. -/
theorem boxAt_sound (gs : List (ℕ × List FT)) (C : Cone3) (B : Box)
    (hwf : ∀ g ∈ gs, GroupOK g) (hB : boxAt gs C = some B)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) : BoxSem gs C u B := by
  unfold boxAt at hB
  split at hB
  case h_2 => cases hB
  rename_i g0 g1 g2 g3 g4 g5 g6 g7
  split at hB
  case h_2 => cases hB
  rename_i sl B0 B1 B2 s0 S s2 e t0 t1 t2 X h0 h1 h2 p0 p1 L h uu a r0 r1 r2 r3 r4 r5 r6 r7
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hB
  split_ifs at hB with hc
  · simp only [Option.some.injEq] at hB
    subst hB
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cC, ce⟩, cL⟩, ch⟩, cR⟩, cB0⟩, cB1⟩, cB2⟩, cS1⟩, cS2⟩, cE⟩ := hc
    have w : ∀ i (hi : i < 8), GroupOK ([g0, g1, g2, g3, g4, g5, g6, g7][i]) := by
      intro i hi; exact hwf _ (List.getElem_mem _)
    have G := fun i (hi : i < 8) (Is : List SrIval) (hr : rowB C [g0, g1, g2, g3, g4, g5, g6, g7][i] = some Is) k (hk : k < Is.length) =>
      rowB_get C _ Is (w i hi) hr u hu hu0 k hk
    have q0 := G 0 (by decide) _ r0 0 (by simp)
    have q10 := G 1 (by decide) _ r1 0 (by simp)
    have q11 := G 1 (by decide) _ r1 1 (by simp)
    have q12 := G 1 (by decide) _ r1 2 (by simp)
    have q20 := G 2 (by decide) _ r2 0 (by simp)
    have q21 := G 2 (by decide) _ r2 1 (by simp)
    have q22 := G 2 (by decide) _ r2 2 (by simp)
    have q23 := G 2 (by decide) _ r2 3 (by simp)
    have q24 := G 2 (by decide) _ r2 4 (by simp)
    have q25 := G 2 (by decide) _ r2 5 (by simp)
    have q26 := G 2 (by decide) _ r2 6 (by simp)
    have q27 := G 2 (by decide) _ r2 7 (by simp)
    have q30 := G 3 (by decide) _ r3 0 (by simp)
    have q31 := G 3 (by decide) _ r3 1 (by simp)
    have q32 := G 3 (by decide) _ r3 2 (by simp)
    have q33 := G 3 (by decide) _ r3 3 (by simp)
    have q34 := G 3 (by decide) _ r3 4 (by simp)
    have q4 := G 4 (by decide) _ r4 0 (by simp)
    have q5 := G 5 (by decide) _ r5 0 (by simp)
    have q6 := G 6 (by decide) _ r6 0 (by simp)
    have q7 := G 7 (by decide) _ r7 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at q0 q10 q11 q12 q20 q21 q22 q23 q24 q25 q26 q27 q30 q31 q32 q33 q34 q4 q5 q6 q7
    refine
      { den_pos := ?_, C_pt := rfl, C_ge := ?_, B0 := q10.2, B1 := q11.2, B2 := q12.2,
        s0 := q20.2, s1 := q21.2, s2 := q22.2, e := q23.2, t0 := q24.2, t1 := q25.2,
        t2 := q26.2, X := q27.2, hd0 := q30.2, hd1 := q31.2, hd2 := q32.2, L := q4.2,
        h := q5.2, pd0 := mem_sub q33.2 (mem_mul q7.2 q30.2),
        pd1 := mem_sub q34.2 (mem_mul q7.2 q31.2),
        pd2 := mem_sub (mem_neg q33.2) (mem_mul q7.2 q32.2),
        R := mem_sub q6.2 (mem_mul (mem_sq q7.2) q5.2),
        pos := ⟨cC, ce, cL, ch, cR, cB0, cB1, cB2⟩, S_pt := ⟨cS1, cS2⟩, e_lt := cE }
    · intro i hi
      interval_cases i
      exacts [q0.1, q10.1, q20.1, q30.1, q4.1, q5.1, q6.1, q7.1]
    · have := q0.2.1
      simp only [List.getD_cons_zero] at this ⊢
      show -(gRat g0 C u 0) * (srTick : ℝ) ≤ ((-sl.lo : ℤ) : ℝ)
      push_cast
      linarith

end Sr2Cap
end Modular
end APSPResearch
