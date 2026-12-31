/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModPriceAlg of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModPrice
set_option maxHeartbeats 1800000

/-!
# R2e: the algebraic half of the barycenter test (Liu (B.3)–(B.5))

Sub-stubs of `modSharePrice_le` that involve no geometry. The variance bound `V` of (B.3) in
the upper-side coordinates `sᵢ = Sᵢ/Δ`, `ε = Σ sᵢ - 2 = E/Δ`, `tᵢ = 2sᵢ - ε = Tᵢ/Δ`,
`cᵢ = mᵢ/tᵢ`, `Ψ = ¼ t₀t₁t₂((Σc)² - 2Σc²)`, `V = Σ_cyc mᵢmⱼ s_k² - εΨ`.

(B.4) was checked numerically with exact fractions on random points (ratio exactly 1, as printed
in Liu; the `8z₀z₁z₂` factor of verify.py's comment is already divided out of the printed `Q_m`).
-/

namespace APSPResearch
namespace Modular

section
variable (z₀ z₁ z₂ m₀ m₁ m₂ : ℝ)

/-- Upper sides `sᵢ = Sᵢ/Δ`. -/
noncomputable def fs (zi : ℝ) : ℝ := fS z₀ z₁ z₂ zi / fDelta z₀ z₁ z₂

/-- The variance bound `V` of (B.3). -/
noncomputable def fV : ℝ :=
  let s₀ := fs z₀ z₁ z₂ z₀
  let s₁ := fs z₀ z₁ z₂ z₁
  let s₂ := fs z₀ z₁ z₂ z₂
  let ε := s₀ + s₁ + s₂ - 2
  let t₀ := 2 * s₀ - ε
  let t₁ := 2 * s₁ - ε
  let t₂ := 2 * s₂ - ε
  let c₀ := m₀ / t₀
  let c₁ := m₁ / t₁
  let c₂ := m₂ / t₂
  let Ψ := t₀ * t₁ * t₂ * ((c₀ + c₁ + c₂) ^ 2 - 2 * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2)) / 4
  m₀ * m₁ * s₂ ^ 2 + m₁ * m₂ * s₀ ^ 2 + m₂ * m₀ * s₁ ^ 2 - ε * Ψ

/-- Liu's `Q_m` of (B.4). -/
def fQ : ℝ :=
  let T₀ := fT z₀ z₁ z₂ z₀
  let T₁ := fT z₀ z₁ z₂ z₁
  let T₂ := fT z₀ z₁ z₂ z₂
  let E := fE z₀ z₁ z₂
  let r₀ := fR z₀ z₁ z₂ z₁ z₂
  let r₁ := fR z₀ z₁ z₂ z₂ z₀
  let r₂ := fR z₀ z₁ z₂ z₀ z₁
  fR3 z₀ z₁ z₂ * (m₁ * m₂ * (T₀ ^ 2 + E ^ 2) + m₂ * m₀ * (T₁ ^ 2 + E ^ 2) +
      m₀ * m₁ * (T₂ ^ 2 + E ^ 2)) +
    m₀ ^ 2 * (z₁ * z₂ * T₁ * T₂ * r₁ * r₂) + m₁ ^ 2 * (z₂ * z₀ * T₂ * T₀ * r₂ * r₀) +
    m₂ ^ 2 * (z₀ * z₁ * T₀ * T₁ * r₀ * r₁)

end

end Modular
end APSPResearch
