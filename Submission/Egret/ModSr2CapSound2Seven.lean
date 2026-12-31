/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound2Seven of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2Hemi
import Submission.Egret.ModSr2CapSound4
import Submission.Egret.ModSr2CapSound5
set_option maxHeartbeats 1800000

/-!
# the cap checker CapSound2 (part 2): (7) at every contact from `ζ`, (5), (6) and the corners
(ModSr2CapSound2Seven)

Reference: `cap.md` §§4–5.

* `Sr2CornerReal s t W e X c U α d0 plus` (normalized units `s₁ = 1`): the **real content of a
  passing `corners` call** — (7) `Σ(1 − W_i)F_i(x_i) ≥ 1` at every contact loss vector `x` that
  obeys the angular alternative of the sign (`Y ≥ c(F(H/q) − d)` with `H = x_a − x_b − X`,
  `(a, b, d) = (0, 2, d₀)` for `plus`, `(2, 0, −d₀)` otherwise), whenever both long losses are
  below the clip `.724`. It is what `sr2Corner_basic` / `Sr2EdHyp.main` (with the clip tests of
  `corners`) yield.
* `sr2CS2_sevenK` (actual units; `k` the `sum_clip` flag, cap.md §4: `b, α` use `I₊`): from one flat triangle `F` (horizontal coordinates
  `(−z/2, 0, z/2)`) with side lengths `l ≤ s` and `|φ − ζ| ≤ 2 − Σ l` (hemisphere, the cap checker), the
  angular data of `angles` (`c ≤ √f·b`, `U ≥ 1/(bI)`, `α ≤ I²/6`, `f s₁² ≤ z²`), the side of the
  threshold for `ζ`, and the corner predicate of that side: (7) in actual units.
-/

namespace APSPResearch
namespace Modular

open Classical Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Seven

/-- The real content of a passing `corners` call (normalized units, `s 1 = 1`). -/
def Sr2CornerReal (s t W : Fin 3 → ℝ) (e X c U α d0 : ℝ) (plus : Bool) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ s i) → x 1 < 1 → e ≤ x 0 + x 1 + x 2 →
    (x 0 < 724 / 1000 → x 2 < 724 / 1000 →
      c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
        (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e) →
    1 ≤ sr2Phi s t W e x

/-- `m_* = min(s₀, s₂) − .724 s₁` (actual units). -/
noncomputable def sr2CS2_m (s : Fin 3 → ℝ) : ℝ := min (s 0) (s 2) - 724 / 1000 * s 1

/-- `I = √(1 − s₁²/(4 m_*²))` (scale invariant). -/
noncomputable def sr2CS2_I (s : Fin 3 → ℝ) : ℝ := Real.sqrt (1 - s 1 ^ 2 / (4 * sr2CS2_m s ^ 2))

/-- `b = (2I/π)(1 + f/6)`. -/
noncomputable def sr2CS2_b (s : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  2 * sr2CS2_I s / Real.pi * (1 + f / 6)

/-- `sum_clip` (cap.md §4, the long-side sum): the corner predicate where the angular
alternative is only assumed when `x₀ + x₂ < .724`. -/
def Sr2CornerRealS (s t W : Fin 3 → ℝ) (e X c U α d0 : ℝ) (plus : Bool) : Prop :=
  ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ s i) → x 1 < 1 → e ≤ x 0 + x 1 + x 2 →
    (x 0 + x 2 < 724 / 1000 →
      c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
        (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e) →
    1 ≤ sr2Phi s t W e x

/-- The corner predicate of a group with `sum_clip = k`. -/
def Sr2CornerRealK : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ →
    Bool → Prop
  | false, s, t, W, e, X, c, U, α, d0, plus => Sr2CornerReal s t W e X c U α d0 plus
  | true, s, t, W, e, X, c, U, α, d0, plus => Sr2CornerRealS s t W e X c U α d0 plus

/-- `I₊ = √(1 − s₁²/Σ²)`, `Σ = s₀ + s₂ − .724 s₁` (the `sum_clip` root, scale invariant). -/
noncomputable def sr2CS2_Is (s : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (1 - s 1 ^ 2 / (s 0 + s 2 - 724 / 1000 * s 1) ^ 2)

/-- The root of the lower half of (5): `I` (`k = false`) or `I₊` (`sum_clip`). -/
noncomputable def sr2CS2_Ip : Bool → (Fin 3 → ℝ) → ℝ
  | false, s => sr2CS2_I s
  | true, s => sr2CS2_Is s

/-- `b = (2I₊/π)(1 + f/6)`. -/
noncomputable def sr2CS2_bp (k : Bool) (s : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  2 * sr2CS2_Ip k s / Real.pi * (1 + f / 6)

/-- Both corner predicates in one shape: the angular alternative may use `x₀, x₂ < .724` and,
with `sum_clip`, `x₀ + x₂ < .724`. -/
theorem sr2CornerK_apply {k : Bool} {s t W : Fin 3 → ℝ} {e X c U α d0 : ℝ} {plus : Bool}
    (h : Sr2CornerRealK k s t W e X c U α d0 plus) (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hxs : ∀ i, x i ≤ s i) (hx1 : x 1 < 1) (hex : e ≤ x 0 + x 1 + x 2)
    (hang : x 0 < 724 / 1000 → x 2 < 724 / 1000 → (k = true → x 0 + x 2 < 724 / 1000) →
      c * (sr2PlF U α ((if plus then x 0 - x 2 - X else x 2 - x 0 + X) / (1 - x 1)) -
        (if plus then d0 else -d0)) ≤ x 0 + x 1 + x 2 - e) :
    1 ≤ sr2Phi s t W e x := by
  cases k with
  | false => exact h x hx0 hxs hx1 hex fun h0 h2 => hang h0 h2 (fun hk => absurd hk (by simp))
  | true =>
    refine h x hx0 hxs hx1 hex fun hs => hang ?_ ?_ fun _ => hs
    · have := hx0 2; linarith
    · have := hx0 0; linarith

/-- `0 < I₊`. -/
theorem sr2CS2_Ip_pos (k : Bool) (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : s 1 < 2 * sr2CS2_m s) :
    0 < sr2CS2_Ip k s := by
  have hm0 : 0 < sr2CS2_m s := by linarith
  cases k with
  | false =>
    show 0 < Real.sqrt (1 - s 1 ^ 2 / (4 * sr2CS2_m s ^ 2))
    apply Real.sqrt_pos.mpr
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  | true =>
    show 0 < Real.sqrt (1 - s 1 ^ 2 / (s 0 + s 2 - 724 / 1000 * s 1) ^ 2)
    have h0 : sr2CS2_m s ≤ s 0 - 724 / 1000 * s 1 := by
      have := min_le_left (s 0) (s 2); simp only [sr2CS2_m]; linarith
    have h2 : sr2CS2_m s ≤ s 2 - 724 / 1000 * s 1 := by
      have := min_le_right (s 0) (s 2); simp only [sr2CS2_m]; linarith
    have hS : s 1 < s 0 + s 2 - 724 / 1000 * s 1 := by linarith
    apply Real.sqrt_pos.mpr
    rw [sub_pos, div_lt_one (by nlinarith)]
    exact pow_lt_pow_left₀ hS hs1.le two_ne_zero

/-- **(5) for a group with `sum_clip = k`** at one contact: the sign of `φ`, the cubic lower
bound with `I₊` (needs `Σ ≤ l₀ + l₂` when `k`), and `|φ| ≤ z u / I`. -/
theorem sr2CS2_angK (k : Bool) (s : Fin 3 → ℝ) (l0 l1 l2 z f : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1 : l1 ≤ s 1)
    (hm0 : sr2CS2_m s ≤ l0) (hm2 : sr2CS2_m s ≤ l2) (hm : s 1 < 2 * sr2CS2_m s)
    (hsum : k = true → s 0 + s 2 - 724 / 1000 * s 1 ≤ l0 + l2)
    (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) :
    (0 ≤ l0 - l2 → 0 ≤ srPhi l0 l1 l2 z) ∧ (l0 - l2 ≤ 0 → srPhi l0 l1 l2 z ≤ 0) ∧
    z * (2 * sr2CS2_Ip k s / Real.pi) * (1 + f / 6) *
      (|l0 - l2| / l1 + sr2CS2_Ip k s ^ 2 / 6 * (|l0 - l2| / l1) ^ 3) ≤ |srPhi l0 l1 l2 z| ∧
    |srPhi l0 l1 l2 z| ≤ z * (|l0 - l2| / l1) / sr2CS2_I s ∧ 0 < sr2CS2_I s := by
  obtain ⟨hsP, hsN, hlo, hhi, hI⟩ := sr2Ang_bounds l0 l1 l2 z (s 1) (sr2CS2_m s) f hz hzl1 hl1
    hm0 hm2 hm hf hfz htri (sr2CS2_I s) (|l0 - l2| / l1) rfl rfl
  refine ⟨hsP, hsN, ?_, hhi, hI⟩
  cases k with
  | false => exact hlo
  | true =>
    have hs1 : 0 < s 1 := lt_of_lt_of_le (lt_of_lt_of_le hz hzl1) hl1
    have h0 : sr2CS2_m s ≤ s 0 - 724 / 1000 * s 1 := by
      have := min_le_left (s 0) (s 2); simp only [sr2CS2_m]; linarith
    have h2 : sr2CS2_m s ≤ s 2 - 724 / 1000 * s 1 := by
      have := min_le_right (s 0) (s 2); simp only [sr2CS2_m]; linarith
    exact sr2Ang_lowerS l0 l1 l2 z (s 1) (s 0 + s 2 - 724 / 1000 * s 1) f hz hzl1 hl1
      (by linarith) (by linarith) (by linarith) (hsum rfl) hf hfz htri (sr2CS2_Is s)
      (|l0 - l2| / l1) rfl rfl

theorem sr2CS2_srF_scale (s e t x k : ℝ) (hk : 0 < k) (he : e ≠ 0) (ht : t ≠ 0) :
    srF (s / k) (e / k) (t / k) (x / k) = srF s e t x := by
  unfold srF
  rw [min_div_div_right hk.le]
  field_simp

set_option maxHeartbeats 3200000 in
/-- **(7) at one contact** (actual units). -/
theorem sr2CS2_sevenK (k : Bool) (s t W : Fin 3 → ℝ) (e X c U α d0 z f ζ : ℝ) (plus : Bool)
    (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e) (hs : ∀ a, 0 < s a) (ht0 : ∀ a, 0 < t a)
    (hX : X = (s 0 - s 2) / s 1)
    (hz : 0 < z) (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ z ^ 2)
    (hm : s 1 < 2 * sr2CS2_m s)
    (hc : 0 < c) (hcb : c ≤ Real.sqrt f * sr2CS2_bp k s f)
    (hU : 1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U) (hα0 : 0 ≤ α) (hα : α ≤ sr2CS2_Ip k s ^ 2 / 6)
    (hsign : (plus = true ∧ -(z / s 1 * sr2CS2_bp k s f) * d0 ≤ ζ / s 1) ∨
      (plus = false ∧ ζ / s 1 < -(z / s 1 * sr2CS2_bp k s f) * d0))
    (hW : Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) X c U α d0 plus)
    (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hF1 : F 1 = 0) (hF0 : F 0 0 = -z / 2)
    (hF2 : F 2 0 = z / 2)
    (hl0 : sr2HemiL0 F ≤ s 0) (hl1 : sr2HemiL1 F ≤ s 1) (hl2 : sr2HemiL2 F ≤ s 2)
    (hζ : |srPhi (sr2HemiL0 F) (sr2HemiL1 F) (sr2HemiL2 F) z - ζ| ≤
      2 - (sr2HemiL0 F + sr2HemiL1 F + sr2HemiL2 F)) :
    1 ≤ (1 - W 0) * srF (s 0) e (t 0) (s 0 - sr2HemiL0 F) +
      (1 - W 1) * srF (s 1) e (t 1) (s 1 - sr2HemiL1 F) +
      (1 - W 2) * srF (s 2) e (t 2) (s 2 - sr2HemiL2 F) := by
  obtain ⟨hzl1, htri⟩ := sr2Hemi_tri_ineq F hz hF1 hF0 hF2
  set l0 := sr2HemiL0 F with hl0d
  set l1 := sr2HemiL1 F with hl1d
  set l2 := sr2HemiL2 F with hl2d
  have hl0n : 0 ≤ l0 := dist_nonneg
  have hl2n : 0 ≤ l2 := dist_nonneg
  have hs1 := hs 1
  set x : Fin 3 → ℝ := ![(s 0 - l0) / s 1, (s 1 - l1) / s 1, (s 2 - l2) / s 1] with hx
  have hx0 : x 0 = (s 0 - l0) / s 1 := rfl
  have hx1 : x 1 = (s 1 - l1) / s 1 := rfl
  have hx2 : x 2 = (s 2 - l2) / s 1 := rfl
  have hl1p : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hY0 : 0 ≤ 2 - (l0 + l1 + l2) := (abs_nonneg _).trans hζ
  have hsumx : x 0 + x 1 + x 2 - e / s 1 = (2 - (l0 + l1 + l2)) / s 1 := by
    rw [hx0, hx1, hx2]; field_simp; linarith
  -- the corner predicate at `x`
  have key : 1 ≤ sr2Phi (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) x := by
    refine sr2CornerK_apply hW x ?_ ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp only [hx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> apply div_nonneg _ hs1.le <;> linarith
    · intro i; fin_cases i <;> simp only [hx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> apply div_le_div_of_nonneg_right _ hs1.le <;> linarith
    · rw [hx1, div_lt_one hs1]; linarith
    · have : 0 ≤ (2 - (l0 + l1 + l2)) / s 1 := div_nonneg hY0 hs1.le
      linarith
    · intro hc0 hc2 hk
      set m := sr2CS2_m s with hmd
      have hm0 : m ≤ l0 := by
        have h1 : (s 0 - l0) < 724 / 1000 * s 1 := by
          rw [hx0, div_lt_iff₀ hs1] at hc0; linarith
        have := min_le_left (s 0) (s 2); simp only [hmd, sr2CS2_m]; linarith
      have hm2 : m ≤ l2 := by
        have h1 : (s 2 - l2) < 724 / 1000 * s 1 := by
          rw [hx2, div_lt_iff₀ hs1] at hc2; linarith
        have := min_le_right (s 0) (s 2); simp only [hmd, sr2CS2_m]; linarith
      have hsum : k = true → s 0 + s 2 - 724 / 1000 * s 1 ≤ l0 + l2 := by
        intro hk'
        have h1 := hk hk'
        rw [hx0, hx2, ← add_div, div_lt_iff₀ hs1] at h1
        linarith
      obtain ⟨hsP, hsN, hlo, hhi, hI⟩ := sr2CS2_angK k s l0 l1 l2 z f hz hzl1 hl1 hm0 hm2
        hm hsum hf hfz htri
      have hIp : 0 < sr2CS2_Ip k s := sr2CS2_Ip_pos k s hs1 hm
      set Ip := sr2CS2_Ip k s with hIpd
      set I := sr2CS2_I s with hId
      set B := sr2CS2_bp k s f with hBd
      have hB : B = 2 * Ip / Real.pi * (1 + f / 6) := rfl
      have hBp : 0 < B := by rw [hB]; have := Real.pi_pos; positivity
      have hsqf : Real.sqrt f ≤ z / s 1 := by
        rw [le_div_iff₀ hs1]
        have : Real.sqrt f * s 1 = Real.sqrt (f * s 1 ^ 2) := by
          rw [Real.sqrt_mul hf, Real.sqrt_sq hs1.le]
        rw [this]; calc Real.sqrt (f * s 1 ^ 2) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt hfz
          _ = z := Real.sqrt_sq hz.le
      have hzb : c ≤ z / s 1 * B := hcb.trans (mul_le_mul_of_nonneg_right hsqf hBp.le)
      set u := |l0 - l2| / l1 with hu
      have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hl1p.le
      have hφs : |srPhi l0 l1 l2 z / s 1| = |srPhi l0 l1 l2 z| / s 1 := by
        rw [abs_div, abs_of_pos hs1]
      have hyq : |(l0 - l2) / s 1| / (l1 / s 1) = u := by
        rw [abs_div, abs_of_pos hs1, hu]; field_simp
      have hcase := sr2Pl_case (x 0 + x 1 + x 2 - e / s 1) (srPhi l0 l1 l2 z / s 1) (ζ / s 1)
        ((l0 - l2) / s 1) (l1 / s 1) (z / s 1 * B) α U c d0
        (by rw [hsumx]; exact div_nonneg hY0 hs1.le)
        (by rw [hsumx, ← sub_div, abs_div, abs_of_pos hs1]
            exact div_le_div_of_nonneg_right hζ hs1.le)
        (div_pos hl1p hs1) (by positivity) hc hzb
        (fun hy => div_nonneg (hsP (by
            have := (div_nonneg_iff.mp hy); rcases this with h | h
            · exact h.1
            · linarith [h.2])) hs1.le)
        (fun hy => div_nonpos_of_nonpos_of_nonneg (hsN (by
            rw [div_nonpos_iff] at hy; rcases hy with h | h
            · linarith [h.2]
            · exact h.1)) hs1.le)
        (by
          rw [hyq, hφs, le_div_iff₀ hs1]
          have h1 : z / s 1 * B * (u + α * u ^ 3) * s 1 = z * B * (u + α * u ^ 3) := by
            field_simp
          rw [h1]
          have h2 : z * B * (u + α * u ^ 3) ≤ z * B * (u + Ip ^ 2 / 6 * u ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [pow_nonneg hu0 3]
          refine h2.trans (le_of_eq_of_le ?_ hlo)
          rw [hB]; ring)
        (by
          rw [hyq, hφs, div_le_iff₀ hs1]
          have h1 : z / s 1 * B * U * u * s 1 = z * B * U * u := by field_simp
          rw [h1]
          refine hhi.trans ?_
          have hBU : 1 / I ≤ B * U := by
            rw [div_le_iff₀ (mul_pos hBp hI)] at hU
            rw [div_le_iff₀ hI]; nlinarith
          have : z * u / I = z * u * (1 / I) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left hBU (by positivity : 0 ≤ z * u)
          linarith)
      have hplus : x 0 - x 2 - X = -((l0 - l2) / s 1) := by
        rw [hx0, hx2, hX]; field_simp; ring
      have hminus : x 2 - x 0 + X = (l0 - l2) / s 1 := by
        rw [hx0, hx2, hX]; field_simp; ring
      have hq : 1 - x 1 = l1 / s 1 := by rw [hx1]; field_simp; ring
      rcases hsign with ⟨hp, hs'⟩ | ⟨hp, hs'⟩
      · subst hp
        simp only [↓reduceIte]
        rw [hplus, hq]
        exact hcase.1 hs'
      · subst hp
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hminus, hq, sub_neg_eq_add]
        exact hcase.2 hs'
  -- back to actual units
  have hsc : ∀ a : Fin 3, srF (s a / s 1) (e / s 1) (t a / s 1) (x a) =
      srF (s a) e (t a) (s a - ![l0, l1, l2] a) := by
    intro a
    have : x a = (s a - ![l0, l1, l2] a) / s 1 := by
      fin_cases a <;> rfl
    rw [this]; exact sr2CS2_srF_scale _ _ _ _ _ hs1 he0.ne' (ht0 a).ne'
  have hk := key
  simp only [sr2Phi, Fin.sum_univ_three, hsc] at hk
  simpa using hk

end Sr2CS2Seven

end Modular
end APSPResearch
