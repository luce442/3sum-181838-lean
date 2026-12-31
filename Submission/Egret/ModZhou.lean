/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZhou of the Egret APSP proof (verifier PR #444). -/
import Submission.OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal
import Submission.OAI.Geometry.HyperbolicGroups.TangentCone
import Mathlib.Tactic
set_option maxHeartbeats 1800000
namespace APSPResearch.Modular
open OAI.LinearAlgebra.SpectralBooks
open scoped Classical
class IsCAT0 (X : Type) [MetricSpace X] : Prop where
  midpoint : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

structure ZhouPlacement : Type 1 where
  X : Type
  [inst : MetricSpace X]
  [complete : CompleteSpace X]
  [cat0 : IsCAT0 X]
  A : X
  B : X
  C : X
  Q : SpectralPlacementPrices ℚ X
  norm : Q.diagonal {A, B, C} ≤ 1
attribute [instance] ZhouPlacement.inst ZhouPlacement.complete ZhouPlacement.cat0
end APSPResearch.Modular
