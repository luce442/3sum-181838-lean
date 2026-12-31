/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZbVar of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZbParts
set_option maxHeartbeats 1800000

/-!
# R2c-V: the variance bound (Liu (B.2)–(B.3)) from the chord estimate (ModZb)

`zbVarianceAlg_done : ZbVarianceAlg`. Steps:
* `zb_corner`: the polygon maximum behind (B.2);
* `zb_lambda`: (B.1) with weights `tᵢ, tⱼ` gives `λ_k ≥ 0`;
* `zb_var_pos`/`zb_var_neg`: the identity (B.3) `V - R² = Σ (a_k E_k + β_k λ_k)` when all
  `β ≥ 0`, and the three-multiplier argument when some `c_k > cᵢ + cⱼ`;
* upper-side facts `0 < sᵢ < 1`, `ε = 2z₀z₁z₂/Δ > 0`.
-/

namespace APSPResearch
namespace Modular

/-- `min x δ · t ≤ x(2s - x)` on `[0,s]` when `t = 2s - ε`, `δ ≤ ε ≤ s`. -/
theorem zb_min_bound (s t ε δ x : ℝ) (hx0 : 0 ≤ x) (hxs : x ≤ s) (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε)
    (hεs : ε ≤ s) (ht : t = 2 * s - ε) : min x δ * t ≤ x * (2 * s - x) := by
  rcases le_total x δ with h | h
  · rw [min_eq_left h, ht]; nlinarith
  · rw [min_eq_right h, ht]; nlinarith

/-- The polygon bound of (B.2). -/
theorem zb_corner (si sj sk ε ti tj tk dk p q : ℝ) (hsi : 0 < si) (hsj : 0 < sj) (hsk : 0 < sk)
    (hsi1 : si ≤ 1) (hsj1 : sj ≤ 1) (hsk1 : sk ≤ 1) (hε : ε = si + sj + sk - 2) (hε0 : 0 < ε)
    (hti : ti = 2 * si - ε) (htj : tj = 2 * sj - ε) (htk : tk = 2 * sk - ε)
    (hdk0 : 0 ≤ dk) (hdk : dk ≤ sk) (hp0 : 0 ≤ p) (hp : p ≤ sj) (hq0 : 0 ≤ q) (hq : q ≤ si)
    (hpq : p + q + dk ≤ 2) :
    ti * p ^ 2 + tj * q ^ 2 ≤ ti * sj ^ 2 + tj * si ^ 2 - ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) := by
  have hεi : ε ≤ si := by linarith
  have hεj : ε ≤ sj := by linarith
  have hεk : ε ≤ sk := by linarith
  have hti0 : 0 < ti := by linarith
  have htj0 : 0 < tj := by linarith
  have htk0 : 0 < tk := by linarith
  have htt : 0 < ti * tj := mul_pos hti0 htj0
  set ℓ := sk - dk with hℓ
  have hE : sk ^ 2 - dk ^ 2 = ℓ * (2 * sk - ℓ) := by rw [hℓ]; ring
  have hp2 : ti * p ^ 2 ≤ ti * sj ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hti0.le
  have hq2 : tj * q ^ 2 ≤ tj * si ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) htj0.le
  rcases le_total ε ℓ with hl | hl
  · have : ε ≤ (sk ^ 2 - dk ^ 2) / tk := by
      rw [le_div_iff₀ htk0, hE, htk]; nlinarith
    nlinarith
  · set δ := ε - ℓ with hδ
    have hδ0 : 0 ≤ δ := by linarith
    have h1 : ε - (sk ^ 2 - dk ^ 2) / tk ≤ δ := by
      have : ℓ ≤ (sk ^ 2 - dk ^ 2) / tk := by
        rw [le_div_iff₀ htk0, hE, htk]; nlinarith [hℓ]
      linarith
    have ha := zb_min_bound sj tj ε δ (sj - p) (by linarith) (by linarith) hδ0 (by linarith) hεj htj
    have hb := zb_min_bound si ti ε δ (si - q) (by linarith) (by linarith) hδ0 (by linarith) hεi hti
    have hsum : δ ≤ min (sj - p) δ + min (si - q) δ := by
      rcases le_total (sj - p) δ with h₁ | h₁ <;> rcases le_total (si - q) δ with h₂ | h₂
      · rw [min_eq_left h₁, min_eq_left h₂]; linarith
      · rw [min_eq_left h₁, min_eq_right h₂]; linarith
      · rw [min_eq_right h₁, min_eq_left h₂]; linarith
      · rw [min_eq_right h₁, min_eq_right h₂]; linarith
    have k1 := mul_le_mul_of_nonneg_left ha hti0.le
    have k2 := mul_le_mul_of_nonneg_left hb htj0.le
    have k3 := mul_le_mul_of_nonneg_left hsum htt.le
    have k4 := mul_le_mul_of_nonneg_left h1 htt.le
    nlinarith

/-- (B.1) with weights `tᵢ, tⱼ` gives `λ_k ≥ 0` (B.2). -/
theorem zb_lambda (si sj sk ε ti tj tk di dj dk Di Dj mk p q : ℝ) (hsi : 0 < si) (hsj : 0 < sj)
    (hsk : 0 < sk) (hsi1 : si ≤ 1) (hsj1 : sj ≤ 1) (hsk1 : sk ≤ 1) (hε : ε = si + sj + sk - 2)
    (hε0 : 0 < ε) (hti : ti = 2 * si - ε) (htj : tj = 2 * sj - ε) (htk : tk = 2 * sk - ε)
    (hmk : 0 < mk) (hdi : di ≤ si) (hdj : dj ≤ sj) (hdk0 : 0 ≤ dk) (hdk : dk ≤ sk)
    (hp0 : 0 ≤ p) (hp : p ≤ dj) (hq0 : 0 ≤ q) (hq : q ≤ di) (hpq : p + q + dk ≤ 2)
    (hB1 : ti * (dj ^ 2 - 2 * Di / mk) + tj * (di ^ 2 - 2 * Dj / mk) ≤ ti * p ^ 2 + tj * q ^ 2) :
    0 ≤ ti * Di + tj * Dj - mk * ti * tj *
      (ε - ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj + (sk ^ 2 - dk ^ 2) / tk)) / 2 := by
  have hc := zb_corner si sj sk ε ti tj tk dk p q hsi hsj hsk hsi1 hsj1 hsk1 hε hε0 hti htj htk
    hdk0 hdk hp0 (hp.trans hdj) hq0 (hq.trans hdi) hpq
  have hti0 : 0 < ti := by linarith
  have htj0 : 0 < tj := by linarith
  have key : ti * tj * ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj) =
      tj * (si ^ 2 - di ^ 2) + ti * (sj ^ 2 - dj ^ 2) := by
    field_simp
  have key2 : ti * (dj ^ 2 - 2 * Di / mk) + tj * (di ^ 2 - 2 * Dj / mk) =
      ti * dj ^ 2 + tj * di ^ 2 - 2 * (ti * Di + tj * Dj) / mk := by
    field_simp; ring
  rw [key2] at hB1
  have h3 : ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) - (tj * (si ^ 2 - di ^ 2) + ti * (sj ^ 2 - dj ^ 2))
      ≤ 2 * (ti * Di + tj * Dj) / mk := by linarith
  have h4 : mk * (ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) -
      (tj * (si ^ 2 - di ^ 2) + ti * (sj ^ 2 - dj ^ 2))) ≤ 2 * (ti * Di + tj * Dj) := by
    have := mul_le_mul_of_nonneg_left h3 hmk.le
    rwa [mul_div_cancel₀ _ hmk.ne'] at this
  have e : mk * ti * tj *
      (ε - ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj + (sk ^ 2 - dk ^ 2) / tk)) =
      mk * (ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) -
        ti * tj * ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj)) := by ring
  rw [e, key]
  linarith

section Core
variable (s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ : ℝ)

/-- `R²` written through `D` and `E` (Σ m = 1). -/
def zbR2 : ℝ :=
  m₀ * m₁ * (s₂ ^ 2 - E₂) + m₁ * m₂ * (s₀ ^ 2 - E₀) + m₂ * m₀ * (s₁ ^ 2 - E₁) -
    (m₀ * D₀ + m₁ * D₁ + m₂ * D₂)

/-- `V` in free `t, ε`. -/
noncomputable def zbVt : ℝ :=
  m₀ * m₁ * s₂ ^ 2 + m₁ * m₂ * s₀ ^ 2 + m₂ * m₀ * s₁ ^ 2 -
    ε * (t₀ * t₁ * t₂ * ((m₀ / t₀ + m₁ / t₁ + m₂ / t₂) ^ 2 -
      2 * ((m₀ / t₀) ^ 2 + (m₁ / t₁) ^ 2 + (m₂ / t₂) ^ 2)) / 4)

/-- `σ = Σ E_l / t_l`. -/
noncomputable def zbSig : ℝ := E₀ / t₀ + E₁ / t₁ + E₂ / t₂

/-- `λ_k = tᵢDᵢ + tⱼDⱼ - ½ m_k tᵢtⱼ (ε - σ)`. -/
noncomputable def zbLam (ti tj Di Dj mk σ : ℝ) : ℝ := ti * Di + tj * Dj - mk * ti * tj * (ε - σ) / 2

/-- **(B.3)**, all `β ≥ 0`. -/
theorem zb_var_pos (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hl₀ : 0 ≤ zbLam ε t₁ t₂ D₁ D₂ m₀ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hl₁ : 0 ≤ zbLam ε t₀ t₂ D₀ D₂ m₁ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hl₂ : 0 ≤ zbLam ε t₀ t₁ D₀ D₁ m₂ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hb₀ : 0 ≤ (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₀ / t₀)
    (hb₁ : 0 ≤ (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₁ / t₁)
    (hb₂ : 0 ≤ (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₂ / t₂) :
    zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
  set β₀ := (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₀ / t₀
  set β₁ := (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₁ / t₁
  set β₂ := (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₂ / t₂
  have key : zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ =
      t₁ * t₂ * β₀ ^ 2 * E₀ + t₀ * t₂ * β₁ ^ 2 * E₁ + t₀ * t₁ * β₂ ^ 2 * E₂ +
        β₀ * zbLam ε t₁ t₂ D₁ D₂ m₀ (zbSig t₀ t₁ t₂ E₀ E₁ E₂) +
        β₁ * zbLam ε t₀ t₂ D₀ D₂ m₁ (zbSig t₀ t₁ t₂ E₀ E₁ E₂) +
        β₂ * zbLam ε t₀ t₁ D₀ D₁ m₂ (zbSig t₀ t₁ t₂ E₀ E₁ E₂) := by
    simp only [zbVt, zbR2, zbLam, zbSig, β₀, β₁, β₂]
    field_simp
    ring
  have : 0 ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ := by
    rw [key]; positivity
  linarith

/-- **(B.3)**, the case `c₂ ≥ c₀ + c₁` (multipliers `c₁, c₀` on `λ₀, λ₁`). -/
theorem zb_var_neg (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hD₂ : 0 ≤ D₂)
    (hl₀ : 0 ≤ zbLam ε t₁ t₂ D₁ D₂ m₀ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hl₁ : 0 ≤ zbLam ε t₀ t₂ D₀ D₂ m₁ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hc : m₀ / t₀ + m₁ / t₁ ≤ m₂ / t₂) :
    zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
  set c₀ := m₀ / t₀
  set c₁ := m₁ / t₁
  set c₂ := m₂ / t₂
  have hc₀ : 0 < c₀ := div_pos hm₀ ht₀
  have hc₁ : 0 < c₁ := div_pos hm₁ ht₁
  set σ := zbSig t₀ t₁ t₂ E₀ E₁ E₂
  -- the multiplier bound
  set B := m₀ * D₀ + m₁ * D₁ + m₂ * D₂ - m₀ * m₁ * t₂ * (ε - σ)
  have hB : 0 ≤ B := by
    have h1 : c₁ * zbLam ε t₁ t₂ D₁ D₂ m₀ σ + c₀ * zbLam ε t₀ t₂ D₀ D₂ m₁ σ =
        m₀ * D₀ + m₁ * D₁ + (c₀ + c₁) * t₂ * D₂ - m₀ * m₁ * t₂ * (ε - σ) := by
      simp only [zbLam, c₀, c₁]; field_simp; ring
    have h2 : (c₀ + c₁) * t₂ * D₂ ≤ m₂ * D₂ := by
      have : (c₀ + c₁) * t₂ ≤ m₂ := by
        have := mul_le_mul_of_nonneg_right hc ht₂.le
        simp only [c₂] at this; rwa [div_mul_cancel₀ _ ht₂.ne'] at this
      exact mul_le_mul_of_nonneg_right this hD₂
    have h3 : 0 ≤ c₁ * zbLam ε t₁ t₂ D₁ D₂ m₀ σ + c₀ * zbLam ε t₀ t₂ D₀ D₂ m₁ σ := by
      positivity
    simp only [B]; linarith
  have key : zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ =
      ε * (t₀ * t₁ * t₂ * ((c₀ + c₁ - c₂) / 2) ^ 2) + m₁ * t₂ * (c₂ - c₀) * E₀ +
        m₀ * t₂ * (c₂ - c₁) * E₁ + B := by
    simp only [zbVt, zbR2, zbSig, B, σ, c₀, c₁, c₂]
    field_simp
    ring
  have : 0 ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ := by
    rw [key]
    have : 0 ≤ c₂ - c₀ := by linarith
    have : 0 ≤ c₂ - c₁ := by linarith
    positivity
  linarith

end Core

/-! ## Upper sides and the assembly -/

theorem zb_upper (z₀ z₁ z₂ : ℝ) (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    0 < fs z₀ z₁ z₂ z₀ ∧ 0 < fs z₀ z₁ z₂ z₁ ∧ 0 < fs z₀ z₁ z₂ z₂ ∧ fs z₀ z₁ z₂ z₀ ≤ 1 ∧
      fs z₀ z₁ z₂ z₁ ≤ 1 ∧ fs z₀ z₁ z₂ z₂ ≤ 1 ∧
      0 < fs z₀ z₁ z₂ z₀ + fs z₀ z₁ z₂ z₁ + fs z₀ z₁ z₂ z₂ - 2 := by
  have hΔ : 0 < (z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁) := by positivity
  have e0 : fs z₀ z₁ z₂ z₀ = z₀ * (z₁ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
    unfold fs fS fDelta fZ; congr 1 <;> ring
  have e1 : fs z₀ z₁ z₂ z₁ = z₁ * (z₀ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
    unfold fs fS fDelta fZ; congr 1 <;> ring
  have e2 : fs z₀ z₁ z₂ z₂ = z₂ * (z₀ + z₁) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
    unfold fs fS fDelta fZ; congr 1 <;> ring
  rw [e0, e1, e2]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hΔ]; nlinarith [mul_pos h₁ h₂, mul_pos (mul_pos h₁ h₂) (add_pos h₁ h₂)]
  · rw [div_le_one hΔ]; nlinarith [mul_pos h₀ h₂, mul_pos (mul_pos h₀ h₂) (add_pos h₀ h₂)]
  · rw [div_le_one hΔ]; nlinarith [mul_pos h₀ h₁, mul_pos (mul_pos h₀ h₁) (add_pos h₀ h₁)]
  · have : z₀ * (z₁ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) +
        z₁ * (z₀ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) +
        z₂ * (z₀ + z₁) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) - 2 =
        2 * z₀ * z₁ * z₂ / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
      field_simp; ring
    rw [this]; positivity

theorem zbG_self (r d : Fin 3 → ℝ) (i : Fin 3) : zbG r d i i = r i ^ 2 := if_pos rfl
theorem zbG_ne (r d : Fin 3 → ℝ) {i j : Fin 3} (h : i ≠ j) :
    zbG r d i j = (r i ^ 2 + r j ^ 2 - d (zbThird i j) ^ 2) / 2 := if_neg h

/-! ### Permutation lemmas over free variables

The assembly below uses (B.2)/(B.3) in the three rotations of the indices. These identities are proved
here once over free variables; at the use sites `ring` would see through the `set` variables
(`tᵢ = 2 sᵢ - ε`, `sᵢ = Sᵢ / Δ`, ...) and normalise far larger terms. -/

theorem zbLam_k0 {ε ti tj Di Dj mk a b c : ℝ}
    (h : 0 ≤ ti * Di + tj * Dj - mk * ti * tj * (ε - (a + b + c)) / 2) :
    0 ≤ zbLam ε ti tj Di Dj mk (c + a + b) := by
  unfold zbLam; rwa [show c + a + b = a + b + c by ring]

theorem zbLam_k1 {ε ti tj Di Dj mk a b c : ℝ}
    (h : 0 ≤ ti * Di + tj * Dj - mk * ti * tj * (ε - (a + b + c)) / 2) :
    0 ≤ zbLam ε ti tj Di Dj mk (a + c + b) := by
  unfold zbLam; rwa [show a + c + b = a + b + c by ring]

theorem zbLam_k2 {ε ti tj Di Dj mk a b c : ℝ}
    (h : 0 ≤ ti * Di + tj * Dj - mk * ti * tj * (ε - (a + b + c)) / 2) :
    0 ≤ zbLam ε ti tj Di Dj mk (a + b + c) := h

theorem zbLam_swap {ε ti tj Di Dj mk σ σ' : ℝ} (h : 0 ≤ zbLam ε ti tj Di Dj mk σ) (e : σ = σ') :
    0 ≤ zbLam ε tj ti Dj Di mk σ' := by
  subst e; unfold zbLam at h ⊢; linarith

theorem zbLam_congr {ε ti tj Di Dj mk σ σ' : ℝ} (h : 0 ≤ zbLam ε ti tj Di Dj mk σ) (e : σ = σ') :
    0 ≤ zbLam ε ti tj Di Dj mk σ' := e ▸ h

theorem zbSig_rot (t₀ t₁ t₂ E₀ E₁ E₂ : ℝ) :
    zbSig t₀ t₁ t₂ E₀ E₁ E₂ = zbSig t₁ t₂ t₀ E₁ E₂ E₀ := by unfold zbSig; ring

/-- (B.3) for the indices rotated by one gives (B.3). -/
theorem zb_rot_le {s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ : ℝ}
    (h : zbR2 s₁ s₂ s₀ m₁ m₂ m₀ D₁ D₂ D₀ E₁ E₂ E₀ ≤ zbVt s₁ s₂ s₀ m₁ m₂ m₀ t₁ t₂ t₀ ε) :
    zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
  have e1 : zbR2 s₁ s₂ s₀ m₁ m₂ m₀ D₁ D₂ D₀ E₁ E₂ E₀ = zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ := by
    unfold zbR2; ring
  have e2 : zbVt s₁ s₂ s₀ m₁ m₂ m₀ t₁ t₂ t₀ ε = zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
    unfold zbVt; ring
  rwa [e1, e2] at h

/-- **R2c-V proved.** -/
theorem zbVarianceAlg_done : ZbVarianceAlg := by
  intro z m r d hz hm hsum hch hds
  obtain ⟨hr, hd, hD, hB1⟩ := hch
  obtain ⟨ps₀, ps₁, ps₂, s₀1, s₁1, s₂1, hε0⟩ := zb_upper (z 0) (z 1) (z 2) (hz 0) (hz 1) (hz 2)
  have hd₀ := hds 0
  have hd₁ := hds 1
  have hd₂ := hds 2
  set s₀ := fs (z 0) (z 1) (z 2) (z 0) with hs₀
  set s₁ := fs (z 0) (z 1) (z 2) (z 1) with hs₁
  set s₂ := fs (z 0) (z 1) (z 2) (z 2) with hs₂
  set ε := s₀ + s₁ + s₂ - 2 with hε
  set t₀ := 2 * s₀ - ε with ht₀
  set t₁ := 2 * s₁ - ε with ht₁
  set t₂ := 2 * s₂ - ε with ht₂
  have pt₀ : 0 < t₀ := by linarith
  have pt₁ : 0 < t₁ := by linarith
  have pt₂ : 0 < t₂ := by linarith
  set D₀ := zbD m r d 0
  set D₁ := zbD m r d 1
  set D₂ := zbD m r d 2
  set E₀ := s₀ ^ 2 - d 0 ^ 2 with hE₀
  set E₁ := s₁ ^ 2 - d 1 ^ 2 with hE₁
  set E₂ := s₂ ^ 2 - d 2 ^ 2 with hE₂
  have nE₀ : 0 ≤ E₀ := by nlinarith [hd 0]
  have nE₁ : 0 ≤ E₁ := by nlinarith [hd 1]
  have nE₂ : 0 ≤ E₂ := by nlinarith [hd 2]
  set σ := zbSig t₀ t₁ t₂ E₀ E₁ E₂ with hσ
  -- λ₀ from the chord (1,2)
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hb⟩ := hB1 1 2 (by decide) t₁ t₂ pt₁ pt₂
  have th : zbThird 1 2 = 0 := rfl
  rw [th] at hpq hb
  have l₀ := zb_lambda s₁ s₂ s₀ ε t₁ t₂ t₀ (d 1) (d 2) (d 0) D₁ D₂ (m 0) p q ps₁ ps₂ ps₀ s₁1
    s₂1 s₀1 (by ring) hε0 rfl rfl rfl (hm 0) hd₁ hd₂ (hd 0) hd₀ hp0 hp hq0 hq hpq hb
  have L₀ : 0 ≤ zbLam ε t₁ t₂ D₁ D₂ (m 0) σ := zbLam_k0 l₀
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hb⟩ := hB1 0 2 (by decide) t₀ t₂ pt₀ pt₂
  have th : zbThird 0 2 = 1 := rfl
  rw [th] at hpq hb
  have l₁ := zb_lambda s₀ s₂ s₁ ε t₀ t₂ t₁ (d 0) (d 2) (d 1) D₀ D₂ (m 1) p q ps₀ ps₂ ps₁ s₀1
    s₂1 s₁1 (by ring) hε0 rfl rfl rfl (hm 1) hd₀ hd₂ (hd 1) hd₁ hp0 hp hq0 hq hpq hb
  have L₁ : 0 ≤ zbLam ε t₀ t₂ D₀ D₂ (m 1) σ := zbLam_k1 l₁
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hb⟩ := hB1 0 1 (by decide) t₀ t₁ pt₀ pt₁
  have th : zbThird 0 1 = 2 := rfl
  rw [th] at hpq hb
  have l₂ := zb_lambda s₀ s₁ s₂ ε t₀ t₁ t₂ (d 0) (d 1) (d 2) D₀ D₁ (m 2) p q ps₀ ps₁ ps₂ s₀1
    s₁1 s₂1 (by ring) hε0 rfl rfl rfl (hm 2) hd₀ hd₁ (hd 2) hd₂ hp0 hp hq0 hq hpq hb
  have L₂ : 0 ≤ zbLam ε t₀ t₁ D₀ D₁ (m 2) σ := zbLam_k2 l₂
  -- R² through D and E
  have hR : m 0 * r 0 ^ 2 + m 1 * r 1 ^ 2 + m 2 * r 2 ^ 2 =
      zbR2 s₀ s₁ s₂ (m 0) (m 1) (m 2) D₀ D₁ D₂ E₀ E₁ E₂ := by
    have hs3 : m 0 + m 1 + m 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
    simp only [zbR2, D₀, D₁, D₂, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (0 : Fin 3) ≠ 1 by decide), zbG_ne r d (show (0 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (1 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (1 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (2 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (2 : Fin 3) ≠ 1 by decide)]
    have a1 : zbThird 0 1 = 2 := rfl
    have a2 : zbThird 0 2 = 1 := rfl
    have a3 : zbThird 1 0 = 2 := rfl
    have a4 : zbThird 1 2 = 0 := rfl
    have a5 : zbThird 2 0 = 1 := rfl
    have a6 : zbThird 2 1 = 0 := rfl
    rw [a1, a2, a3, a4, a5, a6]
    linear_combination (-(m 0 * r 0 ^ 2 + m 1 * r 1 ^ 2 + m 2 * r 2 ^ 2)) * hs3
  have hVe : fV (z 0) (z 1) (z 2) (m 0) (m 1) (m 2) = zbVt s₀ s₁ s₂ (m 0) (m 1) (m 2) t₀ t₁ t₂ ε := by
    simp only [fV, zbVt]
    first | rfl | ring
  rw [hR, hVe]
  have hσ1 : σ = zbSig t₁ t₂ t₀ E₁ E₂ E₀ := hσ.trans (zbSig_rot ..)
  have hσ2 : σ = zbSig t₂ t₀ t₁ E₂ E₀ E₁ := hσ1.trans (zbSig_rot ..)
  have hm₀ := hm 0
  have hm₁ := hm 1
  have hm₂ := hm 2
  have nD₀ := hD 0
  have nD₁ := hD 1
  have nD₂ := hD 2
  by_cases c₂ : m 2 / t₂ ≤ m 0 / t₀ + m 1 / t₁
  · by_cases c₁ : m 1 / t₁ ≤ m 0 / t₀ + m 2 / t₂
    · by_cases c₀ : m 0 / t₀ ≤ m 1 / t₁ + m 2 / t₂
      · exact zb_var_pos s₀ s₁ s₂ (m 0) (m 1) (m 2) t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ pt₀ pt₁ pt₂
          nE₀ nE₁ nE₂ L₀ L₁ L₂ (by linarith) (by linarith) (by linarith)
      · -- `c₀` is the large one: rotate `(0,1,2) → (1,2,0)`
        exact zb_rot_le (zb_var_neg s₁ s₂ s₀ (m 1) (m 2) (m 0) t₁ t₂ t₀ ε D₁ D₂ D₀ E₁ E₂ E₀
          hm₁ hm₂ hm₀ pt₁ pt₂ pt₀ hε0 nE₁ nE₂ nD₀ (zbLam_swap L₁ hσ1) (zbLam_swap L₂ hσ1)
          (by linarith))
    · exact zb_rot_le (zb_rot_le (zb_var_neg s₂ s₀ s₁ (m 2) (m 0) (m 1) t₂ t₀ t₁ ε D₂ D₀ D₁ E₂ E₀ E₁
        hm₂ hm₀ hm₁ pt₂ pt₀ pt₁ hε0 nE₂ nE₀ nD₁ (zbLam_congr L₂ hσ2) (zbLam_swap L₀ hσ2)
        (by linarith)))
  · exact zb_var_neg s₀ s₁ s₂ (m 0) (m 1) (m 2) t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ hm₀ hm₁ hm₂
      pt₀ pt₁ pt₂ hε0 nE₀ nE₁ nD₂ L₀ L₁ (by linarith)
end Modular
end APSPResearch
