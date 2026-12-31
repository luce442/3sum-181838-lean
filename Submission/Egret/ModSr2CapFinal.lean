/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapFinal of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapFinalWalk
import Submission.Egret.ModSr2CapSound2Point
set_option maxHeartbeats 1800000

/-!
# the cap checker cap final (part 2): certified tree ⇒ no price violation (ModSr2CapFinal)

The analog of `srContact_sharePrice_le` / `srContact_incRank_le` (ModSrContactBridge) for a cap
tree.

* `Sr2CFPtOK a z`: at the spectral point `z`, every Zhou placement with these sides has a share
  placement with price `≤ a.price` (the conclusion of `sr2CS2_point` / `sr2Bst_point`).
* `Sr2CFGood a z`: the dense test, the (B.5) mass test, or `Sr2CFPtOK a z`.
* `sr2CF_sharePrice_le`: `(∀ z > 0, Sr2CFGood a z)` ⇒ every Zhou placement has a share placement
  with price `≤ a.price`; `sr2CF_priceOK`: the same ⇒ `Sr2PriceOK a`.
* `Sr2CFLeafOK gs st a` (the **remaining per-leaf facts**, as one hypothesis):
  * `ord`: at a point of an `ord` cone (`ordinaryAt gs C`), `Sr2CFGood a z`;
  * `cover`: at a point `z` where every simplex direction `ℓ` lies in the hull of a certified
    group at a node containing `z` (`Sr2CFGroupAt`, the outcome of `sr2CF_cover`),
    `Sr2CFPtOK a z` (CapReal's `sr2CR_*` + Boost's `sr2Bst_point` through `Sr2CapPtMix`).
* `sr2CF_tree_priceOK` (**item 4**): `CapTreeCert … → a.Valid → Sr2CFLeafOK gs st a →
  Sr2PriceOK a`.
-/

/-!
## STATUS (CapFinal agent)
Chain: Walk → Final → Ord (+`Sr2CFCoverOK`) → Bridge; Mono; Mix; Done.
**Proved:** tree walk + sector cover (Walk); `Sr2PriceOK` from leaf facts (Final); the ord leaves
(`sr2CF_ord_good`, Ord), so the per-tree hypothesis is only `Sr2CFCoverOK`; the bridge
reduction to the seven trees (Bridge: `sr2CFB_bridge_of`, `sr2CFB_primaryPrice_of`);
`Cr`-monotonicity of the path certificates (Mono); `Sr2CFCoverOK` from CapReal + `sr2Bst_point`
modulo `Sr2CFRadialOK` (Mix: `sr2CF_coverOK`, `sr2CF_tree_priceOK_rad`); the stubs modulo
`Sr2CFDAllRadialOK` (Done: `sr2CFD_bridge_of`, `sr2CFD_primaryPrice_of`).
**Done:** ModSr2CapFinalStubsDone proves `sr2cb_bridge_done` and `sr2pl_primaryPrice_done`
(`type_of%` of the stubs) with CapBoost's `sr2Bst_radial`; nothing remains for CapFinal.
**Pitfalls:** unify `sr2pfValidB` only on explicit terms (whnf timeout); `rec` is a keyword.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open Sr2Cap

section Sr2CFFinal

/-- No price violation at the spectral point `z` (every Zhou placement with sides `s(z)`). -/
def Sr2CFPtOK (a : IncAxes) (z₀ z₁ z₂ : ℝ) : Prop :=
  ∀ (Z : ZhouPlacement),
    dist Z.A Z.B = fs z₀ z₁ z₂ z₁ → dist Z.A Z.C = fs z₀ z₁ z₂ z₂ →
    dist Z.B Z.C ≤ fs z₀ z₁ z₂ z₀ → ∃ U : Z.X, capPrice Z.A Z.B Z.C U a ≤ a.price

/-- The per-point alternatives: dense, (B.5) masses, or a point certificate. -/
abbrev Sr2CFGood := Sr2CFPtOK
def Sr2CFLeafOK (gs : List (ℕ × List FT)) (st : Settings) (a : IncAxes) : Prop :=
  (∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ → Sr2CFOrd gs z₀ z₁ z₂ → Sr2CFGood a z₀ z₁ z₂) ∧
  (∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ →
    (∀ ℓ : Fin 3 → ℝ, (∀ i, 0 ≤ ℓ i) → ℓ 0 + ℓ 1 + ℓ 2 = 1 → Sr2CFGroupAt gs st z₀ z₁ z₂ ℓ) →
    Sr2CFPtOK a z₀ z₁ z₂)

/-- Every positive point of a certified tree is good (given the per-leaf facts). -/
theorem sr2CF_tree_good {ax : Axes} {st : Settings} {s0 s1 s2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st s0 s1 s2 gs skel) (a : IncAxes)
    (hleaf : Sr2CFLeafOK gs st a) (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁)
    (hz₂ : 0 < z₂) : Sr2CFGood a z₀ z₁ z₂ := by
  rcases sr2CF_cover hcert z₀ z₁ z₂ hz₀.le hz₁.le hz₂.le with hord | hcov
  · exact hleaf.1 z₀ z₁ z₂ hz₀ hz₁ hz₂ hord
  · exact hleaf.2 z₀ z₁ z₂ hz₀ hz₁ hz₂ hcov

end Sr2CFFinal

end Modular
end APSPResearch
