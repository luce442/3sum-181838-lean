/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZbParts of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModPriceAlg
import Submission.Egret.ModZbBary
set_option maxHeartbeats 1800000

/-!
# R2c+R2d second-level skeleton: `modSharePrice_le` from two parts (ModZb)

Indices follow Liu Appendix geo: `X₀ = A, X₁ = C, X₂ = B`; side `k` is opposite `X_k`, so
`s₀ ↔ d(B,C)`, `s₁ ↔ d(A,B)`, `s₂ ↔ d(A,C)`. Masses `mᵢ` sit at `Xᵢ`; `rᵢ = d(O,Xᵢ)`.

* `ZbChordExists` (geometry, open): at the `m`-barycenter `O` the logarithms `vᵢ ∈ T_O X` have
  `|vᵢ| = rᵢ`, cone sides `d_k ≤` the original sides, `Dᵢ = -(Gm)ᵢ ≥ 0` (first variation), and
  the chord estimate (B.1).
* `ZbVarianceAlg` (real algebra, open here): (B.1) ⇒ (B.2) ⇒ (B.3), `Σ mᵢrᵢ² ≤ V(z,m)` whenever
  the cone sides are below the upper sides `s(z)`.
* `modSharePrice_le_of_parts` (proved): the two-dimensional domain (copositivity at `A,B,C`,
  the cotangent parametrization `zᵢ = cot θⱼ cot θ_k` of the upper sides), the dense branch,
  mass normalization, the half-perimeter reduction of `sharePrice` at `U = O`, and `modB5_alg`.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Statements of the two parts -/

/-- The third index of `{0,1,2}`. -/
def zbThird (i j : Fin 3) : Fin 3 := ⟨(3 - i.val - j.val) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Liu's array `G_ij = (rᵢ² + rⱼ² - d_k²)/2`, `G_ii = rᵢ²`. -/
noncomputable def zbG (r d : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then r i ^ 2 else (r i ^ 2 + r j ^ 2 - d (zbThird i j) ^ 2) / 2

/-- `Dᵢ = -(Gm)ᵢ`. -/
noncomputable def zbD (m r d : Fin 3 → ℝ) (i : Fin 3) : ℝ := -∑ j, zbG r d i j * m j

/-- The data at the barycenter used by (B.2): first variation and the chord estimate (B.1). -/
def ZbChord (m r d : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ (∀ k, 0 ≤ d k) ∧ (∀ i, 0 ≤ zbD m r d i) ∧
    ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
      ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d j ∧ 0 ≤ q ∧ q ≤ d i ∧ p + q + d (zbThird i j) ≤ 2 ∧
        wi * (d j ^ 2 - 2 * zbD m r d i / m (zbThird i j)) +
            wj * (d i ^ 2 - 2 * zbD m r d j / m (zbThird i j)) ≤
          wi * p ^ 2 + wj * q ^ 2

/-- **R2c-G (geometry).** Barycenter, logarithms at it, first variation, tangent prices with
`h₀({o,v₀,v₁,v₂}) ≤ 1`, flat half-planes and the chord estimate (B.1). -/
def ZbChordExists : Prop :=
  ∀ (Z : ZhouPlacement) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 →
      ∃ O : Z.X, ∃ d : Fin 3 → ℝ,
        d 0 ≤ dist Z.B Z.C ∧ d 1 ≤ dist Z.A Z.B ∧ d 2 ≤ dist Z.A Z.C ∧
          ZbChord m ![dist O Z.A, dist O Z.C, dist O Z.B] d

/-- **R2c-V (algebra).** (B.1) ⇒ (B.2) ⇒ (B.3): `Σ mᵢrᵢ² ≤ V(z,m)` below the upper sides. -/
def ZbVarianceAlg : Prop :=
  ∀ (z m r d : Fin 3 → ℝ), (∀ i, 0 < z i) → (∀ i, 0 < m i) → ∑ i, m i = 1 →
    ZbChord m r d → (∀ k, d k ≤ fs (z 0) (z 1) (z 2) (z k)) →
      m 0 * r 0 ^ 2 + m 1 * r 1 ^ 2 + m 2 * r 2 ^ 2 ≤ fV (z 0) (z 1) (z 2) (m 0) (m 1) (m 2)

/-! ## Real facts of valid axes -/

structure ZbAxesFacts (a : IncAxes) : Prop where
  d_pos : (0 : ℝ) < a.d
  r_pos : (0 : ℝ) < a.r
  d_lt_m : (a.d : ℝ) < a.m
theorem zb_axes_facts (a : IncAxes) (ha : a.Valid) : ZbAxesFacts a :=
  ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2.1, by exact_mod_cast ha.2.2⟩
/-! ## The cotangent parametrization of the upper sides -/

section Cot
variable (y₁ y₂ : ℝ)

/-- `y₀ = cot θ₀` from `cot θ₀ cot θ₁ + cot θ₁ cot θ₂ + cot θ₂ cot θ₀ = 1`. -/
noncomputable def zbY0 : ℝ := (1 - y₁ * y₂) / (y₁ + y₂)

theorem zb_fs_cot (h₁ : 0 < y₁) (h₂ : 0 < y₂) (h12 : y₁ * y₂ < 1) :
    let y₀ := zbY0 y₁ y₂
    fs (y₁ * y₂) (y₀ * y₂) (y₀ * y₁) (y₁ * y₂) = 1 / (1 + y₀ ^ 2) ∧
      fs (y₁ * y₂) (y₀ * y₂) (y₀ * y₁) (y₀ * y₂) = 1 / (1 + y₁ ^ 2) ∧
      fs (y₁ * y₂) (y₀ * y₂) (y₀ * y₁) (y₀ * y₁) = 1 / (1 + y₂ ^ 2) := by
  intro y₀
  have hs : 0 < y₁ + y₂ := by linarith
  have h0 : 0 < 1 - y₁ * y₂ := by linarith
  have hZ : y₁ * y₂ + y₀ * y₂ + y₀ * y₁ = 1 := by
    simp only [y₀, zbY0]; field_simp; ring
  have e0 : 1 - y₁ * y₂ = y₀ * (y₁ + y₂) := by simp only [y₀, zbY0]; field_simp
  have hy0 : 0 < y₀ := div_pos h0 hs
  unfold fs fS fDelta fZ
  rw [hZ]
  have a0 : 1 - y₁ * y₂ = y₀ * (y₁ + y₂) := e0
  have a1 : 1 - y₀ * y₂ = y₁ * (y₀ + y₂) := by linarith [hZ]
  have a2 : 1 - y₀ * y₁ = y₂ * (y₀ + y₁) := by linarith [hZ]
  rw [a0, a1, a2]
  have p1 : 0 < y₀ + y₂ := by linarith
  have p2 : 0 < y₀ + y₁ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : 1 + y₀ ^ 2 = (y₀ + y₁) * (y₀ + y₂) := by nlinarith [hZ]
    rw [this]; ring
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : 1 + y₁ ^ 2 = (y₀ + y₁) * (y₁ + y₂) := by nlinarith [hZ]
    rw [this]; ring
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : 1 + y₂ ^ 2 = (y₀ + y₂) * (y₁ + y₂) := by nlinarith [hZ]
    rw [this]; ring

/-- The circumcenter weights `πᵢ = yᵢ/(1+yᵢ²)` make the copositivity test tight. -/
theorem zb_circ (h₁ : 0 < y₁) (h₂ : 0 < y₂) :
    let y₀ := zbY0 y₁ y₂
    4 * (y₀ / (1 + y₀ ^ 2) * (y₁ / (1 + y₁ ^ 2)) * (1 / (1 + y₂ ^ 2)) +
        y₀ / (1 + y₀ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * (1 / (1 + y₁ ^ 2)) +
        y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * (1 / (1 + y₀ ^ 2))) =
      (y₀ / (1 + y₀ ^ 2) + y₁ / (1 + y₁ ^ 2) + y₂ / (1 + y₂ ^ 2)) ^ 2 := by
  intro y₀
  have hs : y₁ + y₂ ≠ 0 := by positivity
  have k : 1 + y₀ ^ 2 = (1 + y₁ ^ 2) * (1 + y₂ ^ 2) / (y₁ + y₂) ^ 2 := by
    simp only [y₀, zbY0]; field_simp; ring
  have hk : y₀ = (1 - y₁ * y₂) / (y₁ + y₂) := rfl
  rw [k, hk]
  field_simp
  ring

theorem zb_cot_inv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.sqrt ((1 - x) / x) ∧ 1 / (1 + Real.sqrt ((1 - x) / x) ^ 2) = x ∧
      Real.sqrt ((1 - x) / x) ^ 2 = (1 - x) / x := by
  have hq : 0 < (1 - x) / x := div_pos (by linarith) hx0
  have h2 := Real.sq_sqrt hq.le
  refine ⟨Real.sqrt_pos.2 hq, ?_, h2⟩
  rw [h2]; field_simp; ring

end Cot

/-- **The two-dimensional domain.** Off the easy part, copositivity puts `(d(B,C), d(A,B), d(A,C))`
below the upper sides of some point of the open simplex, with equality on the last two. -/
theorem zb_domain (x y c : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hxy : 1 < x + y)
    (cop : ∀ πA πB πC : ℝ, 0 ≤ πA → 0 ≤ πB → 0 ≤ πC →
      4 * (πA * πB * x + πA * πC * y + πB * πC * c) ≤ (πA + πB + πC) ^ 2) :
    ∃ z₀ z₁ z₂ : ℝ, 0 < z₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ fs z₀ z₁ z₂ z₁ = x ∧ fs z₀ z₁ z₂ z₂ = y ∧
      c ≤ fs z₀ z₁ z₂ z₀ := by
  obtain ⟨p₁, e₁, q₁⟩ := zb_cot_inv x hx0 hx1
  obtain ⟨p₂, e₂, q₂⟩ := zb_cot_inv y hy0 hy1
  set y₁ := Real.sqrt ((1 - x) / x)
  set y₂ := Real.sqrt ((1 - y) / y)
  have h12 : y₁ * y₂ < 1 := by
    have hsq : (y₁ * y₂) ^ 2 < 1 := by
      rw [mul_pow, q₁, q₂, div_mul_div_comm, div_lt_one (by positivity)]
      nlinarith
    nlinarith [mul_pos p₁ p₂]
  set y₀ := zbY0 y₁ y₂ with hy₀
  have p₀ : 0 < y₀ := div_pos (by linarith) (by linarith)
  obtain ⟨f₀, f₁, f₂⟩ := zb_fs_cot y₁ y₂ p₁ p₂ h12
  refine ⟨y₁ * y₂, y₀ * y₂, y₀ * y₁, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [f₁, e₁]
  · rw [f₂, e₂]
  · rw [f₀]
    have hc := zb_circ y₁ y₂ p₁ p₂
    simp only [] at hc
    rw [← hy₀, e₁, e₂] at hc
    have := cop (y₀ / (1 + y₀ ^ 2)) (y₂ / (1 + y₂ ^ 2)) (y₁ / (1 + y₁ ^ 2)) (by positivity)
      (by positivity) (by positivity)
    have hpos : 0 < y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) := by positivity
    have : y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * c ≤
        y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * (1 / (1 + y₀ ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

theorem zb_fDelta_pos (z₀ z₁ z₂ : ℝ) (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    0 < fDelta z₀ z₁ z₂ := by
  have : fDelta z₀ z₁ z₂ = (z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁) := by unfold fDelta fZ; ring
  rw [this]; positivity

end Modular
end APSPResearch
