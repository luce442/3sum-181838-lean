/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapBoostDefs of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound2Point
set_option maxHeartbeats 1800000

/-!
# Cap item 2: boosted / radial groups, definitions (ModSr2CapBoostDefs)

Reference: `radial.md` (9)–(11), `cap.md` §§3–6.

A radial sector group has a **guide** path (step `U₀`, slope 0, angular bound `f ≤ Z²`, no credit)
and a **main** path whose leaves use the boosted angular bound `f'` and subtract the radial credit
`cr` from the dual cost. Real (actual-unit) certificates:

* `Sr2BstAng … v f cr` — angular data (5) for the bound `f` and, for both signs, corner
  coefficients (7) and a dual exclusion with cost `T*(v) − cr`;
* `Sr2BstPath … ε u₀ λ Leaf` — the path frame of `Sr2CapPathReal` (vertex tests, `u > 0`,
  `N > 0` on `[v₋, v₊]`) with a generic leaf predicate;
* `Sr2BstOrdLeaf` — an ordinary leaf: bound (4) with `f > 0`, and (`f > 1` or `Sr2BstAng … f 0`);
* `Sr2BstGuideLeaf` — `f ≤ Z²` and (`f > 1` or `Sr2BstAng … f 0`);
* `Sr2BstMainLeaf` — the basic bound (4) with `f > 0`, the boosted implication
  (radial.md (9), (10) and the basic bound retaining `t` ⇒ `f' ≤ z²` and `cr ≤ t`, as proved for
  the checker by `sr2IvB_boosted`), and (`f' > 1` or `Sr2BstAng … f' cr`);
* `Sr2CapPathOrdReal`, `Sr2CapPathBoostReal` — the two kinds of path certificates;
* `Sr2CapPtMix` — `Sr2CapPtReal` where every loss direction `x` has an ordinary path
  certificate **or** a boosted one.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstDefs

/-- `A + vZ_* = Σx + u₀U + v(T + λU)` at the loss direction `x`. -/
noncomputable def sr2Bst_AZ (s t m x : Fin 3 → ℝ) (e bs ε u0 lam v : ℝ) : ℝ :=
  x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
    v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)

/-- The dual cost `T*(v)` at tilt `θ` (cap.md §6), before subtracting a credit. -/
noncomputable def sr2Bst_Tst (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v θ : ℝ) : ℝ :=
  Cr * max 0 (sr2Bst_AZ s t m x e bs ε u0 lam v + θ * sr2Dot (sr2CS2_hv t m bs) x) -
    θ * sr2CS2_h s t e * v

/-- Angular data (5) for the bound `f`, and for both signs corner coefficients (7) with a dual
exclusion at cost `T*(v) − cr` (cap.md §§4–6, radial credit `cr`); `k` is the group's `sum_clip`
flag (cap.md §4: `b` and `α` from `I₊`, the angular alternative only below the long-side sum). -/
def Sr2BstAng (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v f cr : ℝ) : Prop :=
  ∃ (k : Bool) (c U α d0 : ℝ), 0 ≤ f ∧ s 1 < 2 * sr2CS2_m s ∧ 0 < c ∧
    c ≤ Real.sqrt f * sr2CS2_bp k s f ∧
    1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U ∧ 0 ≤ α ∧ α ≤ sr2CS2_Ip k s ^ 2 / 6 ∧
    ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs ε u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (sr2Bst_Tst s t m x e bs Cr ε u0 lam v θ - cr)

/-- A path frame (cap.md §3) with a generic leaf predicate. -/
def Sr2BstPath (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam : ℝ) (Leaf : ℝ → Prop) : Prop :=
  ∃ (vlo vhi M r : ℝ), vlo ≤ 0 ∧ 0 ≤ vhi ∧ 0 ≤ M ∧ 0 ≤ r ∧
    (∀ i, sr2CS2_hv t m bs i ≤ M) ∧ (∀ i, -sr2CS2_hv t m bs i ≤ r) ∧
    sr2CS2_h s t e * vlo + Cr * (-sr2Dot (sr2CS2_hv t m bs) x +
      M * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vlo * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ≤ 0 ∧
    0 ≤ sr2CS2_h s t e * vhi - Cr * (sr2Dot (sr2CS2_hv t m bs) x +
      r * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ∧
    ∀ v ∈ Icc vlo vhi, 0 < u0 + lam * v ∧ (∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam v i) ∧ Leaf v

/-- An ordinary leaf: bound (4) with `f > 0`, then `f > 1` (`leaf1`) or the angular/dual test. -/
def Sr2BstOrdLeaf (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v : ℝ) : Prop :=
  ∃ (γ b2 f : ℝ), 0 ≤ b2 ∧ (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2) ∧
    0 < f ∧
    f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
    (1 < f ∨ Sr2BstAng s t m x e bs Cr ε u0 lam v f 0)

/-- A guide leaf (radial.md: the angular argument with `f ≤ Z²` rules out `z₀ ≥ Z`). -/
def Sr2BstGuideLeaf (s t m x : Fin 3 → ℝ) (e bs Cr ε U0 Z v : ℝ) : Prop :=
  ∃ f : ℝ, f ≤ Z ^ 2 ∧ (1 < f ∨ Sr2BstAng s t m x e bs Cr ε U0 0 v f 0)

/-- A boosted main leaf (radial.md (9)–(11)): the basic bound (4) with `f > 0`; the boosted
implication in the normalised scalars `D = G/s₁²`, `u = u₀ + λv`; and the angular/dual test with
`f'` and the credit `cr` (or `f' > 1`). -/
def Sr2BstMainLeaf (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam U0 Z v : ℝ) : Prop :=
  ∃ (γ b2 f f' cr : ℝ), 0 ≤ b2 ∧ (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2) ∧
    0 < f ∧
    f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
    (∀ z r a tt r0 : ℝ, 0 < z → z ≤ 1 → 0 < r → r ≤ (u0 + lam * v) * z →
      sr2CS2_G t e / s 1 ^ 2 * a = z * r →
      sr2CS2_G t e / s 1 ^ 2 * tt = ((u0 + lam * v) * z - r) * r →
      U0 * z - sr2CS2_G t e / s 1 ^ 2 * tt / r ≤ r0 → r0 ≤ U0 * Z →
      (u0 + lam * v) * f / (sr2CS2_G t e / s 1 ^ 2) + b2 * tt ≤ a → f' ≤ z ^ 2 ∧ cr ≤ tt) ∧
    (1 < f' ∨ Sr2BstAng s t m x e bs Cr ε u0 lam v f' cr)

/-- **The ordinary path certificate** at a loss direction `x` (with `leaf1` leaves). -/
def Sr2CapPathOrdReal (s t m x : Fin 3 → ℝ) (e bs Cr : ℝ) : Prop :=
  ∃ (ε u0 lam : ℝ), (ε = 1 ∨ ε = -1) ∧
    Sr2BstPath s t m x e bs Cr ε u0 lam (Sr2BstOrdLeaf s t m x e bs Cr ε u0 lam)

/-- **The boosted path certificate** at a loss direction `x`: a guide path (step `U₀ > 0`,
slope 0, limit `Z > 0`) and a main path, with the same sign `ε`. -/
def Sr2CapPathBoostReal (s t m x : Fin 3 → ℝ) (e bs Cr : ℝ) : Prop :=
  ∃ (ε u0 lam U0 Z : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 < U0 ∧ 0 < Z ∧
    Sr2BstPath s t m x e bs Cr ε U0 0 (Sr2BstGuideLeaf s t m x e bs Cr ε U0 Z) ∧
    Sr2BstPath s t m x e bs Cr ε u0 lam (Sr2BstMainLeaf s t m x e bs Cr ε u0 lam U0 Z)

/-- **The mixed real certificate of one spectral point**: as `Sr2CapPtReal`, but each loss
direction has an ordinary (`Sr2CapPathOrdReal`) or a boosted (`Sr2CapPathBoostReal`) path. -/
def Sr2CapPtMix (a : IncAxes) (z₀ z₁ z₂ : ℝ) : Prop :=
  0 ≤ priceJ z₀ z₁ z₂ a ∧
  ∃ (μ m : Fin 3 → ℝ) (bs Cr : ℝ), (∀ i, 0 < μ i) ∧ μ 0 + μ 1 + μ 2 = 1 ∧ (∀ i, 0 < m i) ∧
    m 0 + m 1 + m 2 = 1 ∧ (∀ i, 0 < srBeta (sr2CS2_t z₀ z₁ z₂) m i) ∧ 0 < bs ∧ 0 ≤ Cr ∧
    0 < sr2CS2_h (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) ∧
    (∀ i, srBeta (sr2CS2_t z₀ z₁ z₂) m i < 2 * srBeta (sr2CS2_t z₀ z₁ z₂) μ i) ∧
    srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ -
        (priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 /
          ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) +
        srUForm (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂)
          (fun i => μ i - m i) (fun i => μ i - m i) ≤
      Cr * sr2CS2_G (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) * bs ^ 2 ∧
    ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, (2 * srBeta (sr2CS2_t z₀ z₁ z₂) μ i / srBeta (sr2CS2_t z₀ z₁ z₂) m i - 1) * x i = 1 →
      Sr2CapPathOrdReal (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) m x (sr2CS2_e z₀ z₁ z₂) bs Cr ∨
      Sr2CapPathBoostReal (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) m x (sr2CS2_e z₀ z₁ z₂) bs Cr

/-- The old leaf certificate is an ordinary leaf. -/
theorem sr2Bst_ordLeaf_of_leaf {s t m x : Fin 3 → ℝ} {e bs Cr ε u0 lam v : ℝ}
    (h : Sr2CapLeafReal s t m x e bs Cr ε u0 lam v) :
    Sr2BstOrdLeaf s t m x e bs Cr ε u0 lam v := by
  obtain ⟨γ, b2, f, c, U, α, d0, hb2, hb2i, hf0, hfdef, hm, hc, hcb, hU, hα0, hα, hsgn⟩ := h
  exact ⟨γ, b2, f, hb2, hb2i, hf0, hfdef, Or.inr ⟨false, c, U, α, d0, hf0.le, hm, hc, hcb, hU, hα0, hα,
    fun plus => by
      obtain ⟨W, θ, h1, h2, h3, h4⟩ := hsgn plus
      exact ⟨W, θ, h1, h2, h3, by simpa [sr2Bst_Tst, sr2Bst_AZ, add_assoc] using h4⟩⟩⟩

/-- The old path certificate is an ordinary one. -/
theorem sr2Bst_ord_of_path {s t m x : Fin 3 → ℝ} {e bs Cr : ℝ}
    (h : Sr2CapPathReal s t m x e bs Cr) : Sr2CapPathOrdReal s t m x e bs Cr := by
  obtain ⟨ε, u0, lam, vlo, vhi, M, r, hε, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨ε, u0, lam, hε, vlo, vhi, M, r, h1, h2, h3, h4, h5, h6, h7, h8,
    fun v hv => ⟨(h9 v hv).1, (h9 v hv).2.1, sr2Bst_ordLeaf_of_leaf (h9 v hv).2.2⟩⟩

theorem sr2Bst_mix_of_real (a : IncAxes) (z₀ z₁ z₂ : ℝ) (h : Sr2CapPtReal a z₀ z₁ z₂) :
    Sr2CapPtMix a z₀ z₁ z₂ := by
  obtain ⟨hJ, μ, m, bs, Cr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hp⟩ := h
  exact ⟨hJ, μ, m, bs, Cr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun x hx hω => Or.inl (sr2Bst_ord_of_path (hp x hx hω))⟩

end Sr2BstDefs

end Modular
end APSPResearch
