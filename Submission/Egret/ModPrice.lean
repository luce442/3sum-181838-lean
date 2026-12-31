/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModPrice of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZhou
set_option maxHeartbeats 1800000

namespace APSPResearch
namespace Modular

open Classical

/-- Normalized incidence axes and a proposed price (Liu `barycenter(l,w,r,m,d)`). -/
structure IncAxes where
  l : ℚ
  w : ℚ
  r : ℚ
  m : ℚ
  d : ℚ
  price : ℚ

/-- Only the three positivity tests used by this price argument. -/
def IncAxes.Valid (a : IncAxes) : Prop := 0 < a.d ∧ 0 < a.r ∧ a.d < a.m

/-- Weights `(t,p,q) = ((r+m-d)/2, m/2, (r+d)/2)` of the price formula. -/
def IncAxes.t (a : IncAxes) : ℚ := (a.r + a.m - a.d) / 2
def IncAxes.p (a : IncAxes) : ℚ := a.m / 2
def IncAxes.q (a : IncAxes) : ℚ := (a.r + a.d) / 2

section Forms
variable (z₀ z₁ z₂ : ℝ)

def fZ : ℝ := z₀ + z₁ + z₂
def fDelta : ℝ := (fZ z₀ z₁ z₂ - z₀) * (fZ z₀ z₁ z₂ - z₁) * (fZ z₀ z₁ z₂ - z₂)
/-- Upper sides numerators `Sᵢ = zᵢ (Z - zᵢ) Z`. -/
def fS (zi : ℝ) : ℝ := zi * (fZ z₀ z₁ z₂ - zi) * fZ z₀ z₁ z₂
def fE : ℝ := 2 * z₀ * z₁ * z₂
def fT (zi : ℝ) : ℝ := 2 * fS z₀ z₁ z₂ zi - fE z₀ z₁ z₂
/-- `rᵢ = (z_j+z_k) Z - z_j z_k`. -/
def fR (zj zk : ℝ) : ℝ := (zj + zk) * fZ z₀ z₁ z₂ - zj * zk
def fR3 : ℝ := fR z₀ z₁ z₂ z₁ z₂ * fR z₀ z₁ z₂ z₂ z₀ * fR z₀ z₁ z₂ z₀ z₁

/-- The dense form `price·Δ - (S₀ + w S₁ + l S₂)`. -/
def fDense (a : IncAxes) : ℝ :=
  (a.price : ℝ) * fDelta z₀ z₁ z₂ -
    (fS z₀ z₁ z₂ z₀ + (a.w : ℝ) * fS z₀ z₁ z₂ z₁ + (a.l : ℝ) * fS z₀ z₁ z₂ z₂)

/-- `J = price·Δ - (S₀ + (w-p) S₁ + (l-q) S₂)`. -/
def fJ (a : IncAxes) : ℝ :=
  (a.price : ℝ) * fDelta z₀ z₁ z₂ -
    (fS z₀ z₁ z₂ z₀ + ((a.w : ℝ) - a.p) * fS z₀ z₁ z₂ z₁ + ((a.l : ℝ) - a.q) * fS z₀ z₁ z₂ z₂)

/-- The degree-twelve mass form for masses `(m₀,m₁,m₂)` (verify.py `polynomials`). -/
def fMass (a : IncAxes) (m₀ m₁ m₂ : ℝ) : ℝ :=
  let r3 := fR3 z₀ z₁ z₂
  let T₀ := fT z₀ z₁ z₂ z₀
  let T₁ := fT z₀ z₁ z₂ z₁
  let T₂ := fT z₀ z₁ z₂ z₂
  let E := fE z₀ z₁ z₂
  let r₀ := fR z₀ z₁ z₂ z₁ z₂
  let r₁ := fR z₀ z₁ z₂ z₂ z₀
  let r₂ := fR z₀ z₁ z₂ z₀ z₁
  let left := 4 * r3 * fJ z₀ z₁ z₂ a ^ 2
  let factor := (a.t : ℝ) ^ 2 * (m₁ * m₂) + (a.q : ℝ) ^ 2 * (m₂ * m₀) + (a.p : ℝ) ^ 2 * (m₀ * m₁)
  let right := m₁ * m₂ * (r3 * (T₀ ^ 2 + E ^ 2)) + m₂ * m₀ * (r3 * (T₁ ^ 2 + E ^ 2)) +
    m₀ * m₁ * (r3 * (T₂ ^ 2 + E ^ 2)) +
    m₀ ^ 2 * (z₁ * z₂ * T₁ * T₂ * r₁ * r₂) + m₁ ^ 2 * (z₂ * z₀ * T₂ * T₀ * r₂ * r₀) +
    m₂ ^ 2 * (z₀ * z₁ * T₀ * T₁ * r₀ * r₁)
  (m₀ + m₁ + m₂) * (m₀ * m₁ * m₂) * left - factor * right

end Forms

/-- In this specialization the BC pair has coefficient zero. -/
noncomputable def capPrice {X : Type} [MetricSpace X] (A B C U : X) (a : IncAxes) : ℝ :=
  ((a.w : ℝ) - a.p) * dist A B + ((a.l : ℝ) - a.q) * dist A C +
    ((a.t : ℝ) * dist U A + (a.q : ℝ) * dist U C + (a.p : ℝ) * dist U B)
/-- The corresponding margin for 3SUM. The old fJ remains in the generic auxiliary lemmas. -/
noncomputable def priceJ (z₀ z₁ z₂ : ℝ) (a : IncAxes) : ℝ :=
  (a.price : ℝ) * fDelta z₀ z₁ z₂ -
    (0 * fS z₀ z₁ z₂ z₀ + ((a.w : ℝ) - a.p) * fS z₀ z₁ z₂ z₁ + ((a.l : ℝ) - a.q) * fS z₀ z₁ z₂ z₂)

end Modular
end APSPResearch
