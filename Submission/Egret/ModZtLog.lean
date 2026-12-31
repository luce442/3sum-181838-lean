/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZtLog of the Egret APSP proof (verifier PR #444). -/
import Submission.OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import Submission.Egret.OAISpec.LinearAlgebra.SpectralBooks.PlacedDiagonal
import Submission.Egret.OAISpec.LinearAlgebra.SpectralBooks.BinaryJointConvexity
import Submission.OAI.Geometry.HyperbolicGroups.ConeData
set_option maxHeartbeats 1800000

/-!
# ZbChordTri (T1): tangent-cone prices do not exceed the prices of the sites (ModZt)

`zt_logPrices`: for spectral placement prices `H` on a CAT(0) space `X` and a base point `o`,
there are spectral placement prices `H'` on the completed tangent cone `T_o X` such that
`H'.diagonal (log '' S) ≤ H.diagonal S` for every finite family of sites.

`H'` is OAI's metric blowup (`SpectralPlacementPrices.blowup`) along our own pointed
approximation `zt_pointed_approx`. That approximation is OAI's `tangentCone_pointed_approx`
with one change: it uses exact ray representatives at represented points, so the image of
`log x` stays within `o(scale)` of the geodesic germ `[o, x](scale)`. The price bound then
follows from synchronized convexity toward the collapsed placement at `o`
(`price_binaryDiagonal_le_of_fraction`, proved for every field by
`rawDiagonalJointConvexity`) and the transport bound `diagonal_transport`.
-/

namespace APSPResearch
namespace Modular

open Filter Topology UniformSpace
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical

section Approx
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- A ray representative of a cone point at precision `n`, exact on represented points. -/
noncomputable def ztRep (p : TangentCone h o) (n : ℕ) : TangentRay h o :=
  if hp : ∃ r : TangentRay h o, (r : TangentCone h o) = p then hp.choose
  else (Completion.denseRange_coe.exists_dist_lt p
    (show 0 < TangentCone.shrink n / 4 by have := TangentCone.shrink_pos n; positivity)).choose

theorem ztRep_dist (p : TangentCone h o) (n : ℕ) :
    dist p (ztRep h o p n : TangentCone h o) < TangentCone.shrink n / 4 := by
  unfold ztRep
  split_ifs with hp
  · rw [hp.choose_spec, dist_self]; have := TangentCone.shrink_pos n; positivity
  · exact (Completion.denseRange_coe.exists_dist_lt p
      (show 0 < TangentCone.shrink n / 4 by have := TangentCone.shrink_pos n; positivity)).choose_spec

/-- At a represented point the representative does not depend on the precision. -/
theorem ztRep_log (x : X) (n : ℕ) :
    ztRep h o (TangentCone.log h o x) n =
      (⟨TangentRay.log h o x, rfl⟩ : ∃ r : TangentRay h o,
        (r : TangentCone h o) = TangentCone.log h o x).choose := by
  unfold ztRep
  rw [dif_pos ⟨TangentRay.log h o x, rfl⟩]

/-- A pointed approximation of the completed tangent cone that tracks geodesic germs. -/
theorem zt_pointed_approx :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale atTop (𝓝[>] 0) ∧
      (∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i) atTop
        (𝓝 (dist p q))) ∧
      ∀ x : X, Tendsto (fun i => dist (point i (TangentCone.log h o x))
        (CATZero.segment h o x (scale i)) / scale i) atTop (𝓝 0) := by
  classical
  let I := Finset (TangentCone h o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
      dist (TangentCone.approxDist h o (ztRep h o p i.2) (ztRep h o q i.2) k)
        (dist (ztRep h o p i.2) (ztRep h o q i.2)) < TangentCone.shrink i.2 / 2 := by
    have hev (p q : TangentCone h o) : ∀ᶠ k : ℕ in atTop,
        dist (TangentCone.approxDist h o (ztRep h o p i.2) (ztRep h o q i.2) k)
          (dist (ztRep h o p i.2) (ztRep h o q i.2)) < TangentCone.shrink i.2 / 2 :=
      (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto h o _ _)) _
        (by have := TangentCone.shrink_pos i.2; positivity)
    exact ((eventually_ge_atTop i.2).and ((i.1.eventually_all).2
      (fun p _ => (i.1.eventually_all).2 (fun q _ => hev p q)))).exists
  choose k hk hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk hsnd
  refine ⟨fun i => TangentCone.shrink (k i),
    fun i p => TangentCone.atScale h o (TangentCone.shrink (k i)) (ztRep h o p i.2),
    fun i => TangentCone.shrink_pos _, TangentCone.shrink_tendsto.comp hkt, ?_, ?_⟩
  · intro p q
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
      hsnd).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
    have hp : p ∈ i.1 := hi.1 (by simp)
    have hq : q ∈ i.1 := hi.1 (by simp)
    have h1 := hdist i p hp q hq
    have hnear := dist_dist_dist_le p q (ztRep h o p i.2 : TangentCone h o)
      (ztRep h o q i.2 : TangentCone h o)
    rw [Completion.dist_eq] at hnear
    have hrp := ztRep_dist h o p i.2
    have hrq := ztRep_dist h o q i.2
    change dist (TangentCone.approxDist h o (ztRep h o p i.2) (ztRep h o q i.2) (k i))
      (dist p q) < ε
    have h2 : dist (dist (ztRep h o p i.2) (ztRep h o q i.2)) (dist p q) <
        TangentCone.shrink i.2 / 2 := by
      rw [dist_comm]; linarith
    calc _ ≤ _ := dist_triangle _ (dist (ztRep h o p i.2) (ztRep h o q i.2)) _
      _ < TangentCone.shrink i.2 / 2 + TangentCone.shrink i.2 / 2 := add_lt_add h1 h2
      _ = TangentCone.shrink i.2 := by ring
      _ < ε := he
  · intro x
    set R := (⟨TangentRay.log h o x, rfl⟩ : ∃ r : TangentRay h o,
        (r : TangentCone h o) = TangentCone.log h o x).choose with hR
    have hRs : (R : TangentCone h o) = TangentCone.log h o x :=
      (⟨TangentRay.log h o x, rfl⟩ : ∃ r : TangentRay h o,
        (r : TangentCone h o) = TangentCone.log h o x).choose_spec
    have hlim := (TangentCone.approxDist_tendsto h o R (TangentRay.log h o x)).comp hkt
    have h0 : dist R (TangentRay.log h o x) = 0 := by
      rw [← Completion.dist_eq, hRs]; exact dist_self _
    rw [h0] at hlim
    refine hlim.congr fun i => ?_
    simp only [Function.comp_apply, TangentCone.approxDist, ztRep_log]
    congr 2
    simp [TangentCone.atScale, TangentRay.log]

end Approx

section Prices

/-- **T1. Tangent prices.** The blown-up prices on the completed tangent cone do not exceed
the prices of the sites under `log`. -/
theorem zt_logPrices {K : Type*} [Field K] {X : Type} [MetricSpace X]
    (H : SpectralPlacementPrices K X) (hX : CATZero X) (o : X) :
    ∃ H' : SpectralPlacementPrices K (TangentCone hX o),
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        H'.diagonal (Finset.univ.image fun a => TangentCone.log hX o (x a)) ≤
          H.diagonal (Finset.univ.image x) := by
  obtain ⟨s, f, hs, hs0, hd, hlog⟩ := zt_pointed_approx hX o
  let u := Ultrafilter.of (atTop : Filter (Finset (TangentCone hX o) × ℕ))
  have hu : (u : Filter (Finset (TangentCone hX o) × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  have hd' : ∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) (u : Filter _)
      (𝓝 (dist p q)) := fun p q => (hd p q).mono_left hu
  refine ⟨H.blowup u s hs f (TangentCone.vertex hX o) hd', ?_⟩
  intro ι _ _ x
  set D := SiteTensor.Raw.diagonal ι K (Fin 2)
  rw [← SpectralPlacementPrices.price_binaryDiagonal_eq,
    ← SpectralPlacementPrices.price_binaryDiagonal_eq]
  have hlim := SpectralPlacementPrices.tendsto_blowupFamily_price (fun _ => H) u s hs f
    (TangentCone.vertex hX o) hd' D (fun a => TangentCone.log hX o (x a))
  have hg : Tendsto (fun i => H.price D x + ∑ a, dist (f i (TangentCone.log hX o (x a)))
      (CATZero.segment hX o (x a) (s i)) / s i) (u : Filter _) (𝓝 (H.price D x + 0)) := by
    apply tendsto_const_nhds.add
    rw [show (0 : ℝ) = ∑ _a : ι, (0 : ℝ) by simp]
    exact tendsto_finset_sum _ fun a _ => (hlog (x a)).mono_left hu
  rw [add_zero] at hg
  refine le_of_tendsto_of_tendsto hlim hg ?_
  have hev : ∀ᶠ i in (atTop : Filter (Finset (TangentCone hX o) × ℕ)), s i ≤ 1 :=
    (tendsto_nhds_of_tendsto_nhdsWithin hs0).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hu hev] with i hi
  have hsi := hs i
  set seg := fun a => CATZero.segment hX o (x a) (s i)
  have hst : s i ∈ Set.Icc (0 : ℝ) 1 := ⟨hsi.le, hi⟩
  -- synchronized convexity toward the collapsed placement
  have hconv := SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction H
    (SiteTensor.rawDiagonalJointConvexity K) (fun _ => o) seg x (s i) hst
    (fun a => by
      simp only [seg]; rw [dist_comm]; exact CATZero.segment_left hX o (x a) hst)
    (fun a => CATZero.segment_right hX o (x a) hst)
  rw [H.collapsed, mul_zero, zero_add] at hconv
  -- transport from the germs to the approximating points
  have htr := H.diagonal_transport (fun a => f i (TangentCone.log hX o (x a))) seg
  rw [← H.price_binaryDiagonal_eq, ← H.price_binaryDiagonal_eq, Real.dist_eq] at htr
  have htr' := (le_abs_self _).trans htr
  change H.price D (fun a => f i (TangentCone.log hX o (x a))) / s i ≤ _
  rw [div_le_iff₀ hsi, add_mul, Finset.sum_mul]
  have hsum : ∑ a, dist (f i (TangentCone.log hX o (x a))) (seg a) / s i * s i =
      ∑ a, dist (f i (TangentCone.log hX o (x a))) (seg a) :=
    Finset.sum_congr rfl fun a _ => div_mul_cancel₀ _ hsi.ne'
  rw [hsum]
  linarith

end Prices

end Modular
end APSPResearch
