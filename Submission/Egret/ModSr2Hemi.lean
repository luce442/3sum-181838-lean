/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2Hemi of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactHemi
set_option maxHeartbeats 1800000

/-!
# the cap checker — Hemisphere comparison across independent further centers (ModSr2Hemi)

Reference: `gaussian.md` (claim + "Apply the comparison before choosing a
contact"), `cap.md` §1 (iterated tangent-cone price laws), §4 (one scalar `ζ` for **all**
contacts), §6 (second route: recentre in the second cone and take logarithms again).

## Form consumed by the cap checker (cap soundness)

Fix the *base* data: a CAT(0) cone `W` (`T : ConeData W`, `hW : CATZero W`) with prices
`H : SpectralPlacementPrices ℚ W`, a unit opposite pair `(up, um)` (the horizontal line), a parallel
triple `w` with horizontal coordinates `(-z/2, 0, z/2)` relative to `w 1` (`hcoord`), `z > 0`, and
`H.diagonal (2·w) ≤ 2` (`hscale2`, supplied by `sr_zt_logPrices_scale` when `W` is a tangent cone).

* `Sr2HemiDom T hW H up um w z F` — a flat triangle `F : Fin 3 → ℝ³` with `F 1 = 0`,
  `F 0 0 = -z/2`, `F 2 0 = z/2` is *dominated by the base*: for all horizontal shifts `σ, δ`,
  `meanWidth (F ∪ {δ e₀}) ≤ H.diagonal (shift_σ w ∪ {shift_{σ+δ} (w 1)})`.
  This is exactly the inequality `h(P ∪ {c(∓L)}) ≥ L + H_±(F)` of gaussian.md before the limit.
* `sr2Hemi_zeta` (**main result**): there is ONE `ζ : ℝ` such that **every** dominated
  triangle `F` satisfies `|srPhi l₀ l₁ l₂ z - ζ| ≤ 2 - (l₀ + l₁ + l₂)` with
  `l₀ = dist (F 1) (F 2)`, `l₁ = dist (F 0) (F 2)`, `l₂ = dist (F 0) (F 1)`.
  No nonemptiness hypothesis; the quantifier is over all dominated triangles at once, so contacts
  from different routes / different further centers share the same `ζ`.
* Sources of dominated triangles:
  - `sr2Hemi_dom_chord`: a chord contact at a differentiability point of `[w i, w j]` inside `W`
    (the contact of the existing `sr_hemisphere_pair_bound`), with side lengths the log distances.
  - `sr2Hemi_dom_log` (**further logarithms**): for any parallel center `p` of `W` and any price
    `Hp` on `TangentCone hW p` dominated by `H` under `log p` (e.g. from `zt_logPrices` /
    `sr_zt_logPrices_scale`), a triangle dominated by the *logged* base data
    `(Tp, Hp, ep, em, log p ∘ w)` — with `ep/em = log p (shift_{±1} p)` — is dominated by the
    original base data.  `sr2Hemi_log_setup` supplies all the hypotheses (opposite unit pair,
    parallel triple, same `hcoord`) at the new level, so this composes to any finite chain of
    centers, and different contacts may use different chains.
  - `sr2Hemi_dom_chord_log`: the one-step composite (recentre at a parallel `p`, then chord
    contact in the new cone), i.e. the §6 second route.
* `sr2Hemi_pair`: the pair bound `w₊(F) + w₋(G) ≤ 1` for any two dominated triangles
  (generalizes `sr_hemisphere_pair_bound`); `sr2Hemi_pair_len`: its side-length form.
* `sr2Hemi_zeta_routes`: the two-route corollary in pure side-length form (first-route chord
  contacts in `W` and second-route chord contacts after recentring at any parallel `p`).
* `sr2Hemi_bary_parallel`: a weighted barycenter of parallel points is parallel, so recentring at
  a barycenter of the (parallel) triple is a legal further center ("the horizontal factor
  survives", cap.md §6).
* `sr2Hemi_tri_ineq`: the scaled triangle inequalities and `z ≤ l₁` for any triangle with the
  coordinate normalisation (generalizes `sr_contact_tri_ineq`), for `sr_angular_relaxation`.

The iterated tangent-cone laws (germs `h/t`, joint convexity in the limit) are supplied by the
library: `zt_logPrices` produces a full `SpectralPlacementPrices` on every tangent cone, and
`TangentCone.catZero` makes each tangent cone a CAT(0) cone again, so no new analysis is needed
for them. The baseline/increment argument (`B, B', P±`, `d → ∞`) is the proof of
`sr2Hemi_pair_core` (with `L` in place of `d` and `√L` as the far offset).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace

section Sr2Hemi

/-- A flat triangle `F` in `ℝ³` with horizontal coordinates `(-z/2, 0, z/2)` (and `F 1 = 0`)
whose shifted mean widths are dominated by the base prices of the shifted triples. -/
def Sr2HemiDom {W : Type} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (H : SpectralPlacementPrices ℚ W) (up um : W) (w : Fin 3 → W) (z : ℝ)
    (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  F 1 = 0 ∧ F 0 0 = -z / 2 ∧ F 2 0 = z / 2 ∧
    ∀ σ δ : ℝ,
      meanWidth (insert (δ • EuclideanSpace.single 0 1) ({F 0, F 1, F 2} : Finset _))
          (Finset.insert_nonempty _ _) ≤
        H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
          srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)}

/-- Side lengths of a flat triangle: `l₀` opposite vertex 0, etc. -/
noncomputable def sr2HemiL0 (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ := dist (F 1) (F 2)
noncomputable def sr2HemiL1 (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ := dist (F 0) (F 2)
noncomputable def sr2HemiL2 (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ := dist (F 0) (F 1)

set_option maxHeartbeats 2400000 in
/-- **Core pair bound** (gaussian.md, the baseline argument): two independently obtained flat
triangles dominated by the same base satisfy `w₊(p) + w₋(q) ≤ 1`. -/
theorem sr2Hemi_pair_core
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    (p0 p1 p2 q0 q1 q2 : EuclideanSpace ℝ (Fin 3)) (hp1 : p1 = 0) (hq1 : q1 = 0)
    (hmw1 : ∀ σ δ : ℝ,
      meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
          (Finset.insert_nonempty _ _) ≤
        H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
          srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)})
    (hmw2 : ∀ σ δ : ℝ,
      meanWidth (insert (δ • EuclideanSpace.single 0 1) ({q0, q1, q2} : Finset _))
          (Finset.insert_nonempty _ _) ≤
        H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
          srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)}) :
    srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _) ≤ 1 := by
  -- Bound the sum of shifted mean widths for all large `L` with `R = √L`, then let `L → ∞`.
  let fLHS : ℝ → ℝ := fun L =>
    (meanWidth (insert (-(2 * L) • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
        (Finset.insert_nonempty _ _) - 2 * L) +
    (meanWidth (insert ((2 * L + Real.sqrt L) • EuclideanSpace.single 0 1) ({q0, q1, q2} : Finset _))
        (Finset.insert_nonempty _ _) - (2 * L + Real.sqrt L))
  have hlim_LHS : Tendsto fLHS atTop
      (𝓝 (srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
          srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _))) := by
    have h2L : Tendsto (fun L : ℝ => 2 * L) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have h2LR : Tendsto (fun L : ℝ => 2 * L + Real.sqrt L) atTop atTop :=
      h2L.atTop_add_atTop (Real.tendsto_sqrt_atTop)
    have hp1_lim : Tendsto (fun L : ℝ =>
        meanWidth (insert (-(2 * L) • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
          (Finset.insert_nonempty _ _) - 2 * L) atTop
        (𝓝 (srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _))) := by
      have h0p : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({p0, p1, p2} : Finset _) := by simp [hp1]
      have h := (sr_tendsto_halfWidthPos (T := {p0, p1, p2}) h0p).comp h2L
      refine h.congr fun L => ?_
      simp only [Function.comp_apply, srE0, neg_smul]
    have hp2_lim : Tendsto (fun L : ℝ =>
        meanWidth (insert ((2 * L + Real.sqrt L) • EuclideanSpace.single 0 1) ({q0, q1, q2} : Finset _))
          (Finset.insert_nonempty _ _) - (2 * L + Real.sqrt L)) atTop
        (𝓝 (srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _))) := by
      have h0q : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({q0, q1, q2} : Finset _) := by simp [hq1]
      have h := (sr_tendsto_halfWidthNeg (T := {q0, q1, q2}) h0q).comp h2LR
      refine h.congr fun L => ?_
      simp only [Function.comp_apply, srE0]
    exact hp1_lim.add hp2_lim
  set Dmax := max (dist (w 0) (w 1) ^ 2) (dist (w 2) (w 1) ^ 2) + 1
  have hDmax : 0 < Dmax := by positivity
  let fRHS : ℝ → ℝ := fun L => 1 + 3 * Dmax / (2 * (Real.sqrt L - z / 2))
  have hlim_RHS : Tendsto fRHS atTop (𝓝 1) := by
    have hden : Tendsto (fun L : ℝ => 2 * (Real.sqrt L - z / 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.atTop_add tendsto_const_nhds)
    have h0 : Tendsto (fun L : ℝ => 3 * Dmax / (2 * (Real.sqrt L - z / 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hlim_LHS hlim_RHS ?_
  filter_upwards [eventually_ge_atTop (max 1 ((z / 2 + 1) ^ 2))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set R := Real.sqrt L
  have hR_gt : z / 2 + 1 ≤ R := by
    have h1 : (z / 2 + 1) ^ 2 ≤ L := (le_max_right _ _).trans hL
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  have hRz : 0 < R - z / 2 := by linarith
  have hR2L : R ≤ 2 * L := by
    have hsq : R ^ 2 ≤ (2 * L) ^ 2 := by rw [Real.sq_sqrt hL0.le]; nlinarith
    nlinarith [Real.sqrt_nonneg L]
  -- Define the shifted point sets `Ap`, `Am`, `bm`, `bp'`.
  set Ap : Finset W := {srShift T hW up um L (w 0), srShift T hW up um L (w 1), srShift T hW up um L (w 2)}
  set Am : Finset W := {srShift T hW up um (-L) (w 0), srShift T hW up um (-L) (w 1), srShift T hW up um (-L) (w 2)}
  set bm : W := srShift T hW up um (-L) (w 1)
  set bp' : W := srShift T hW up um (L + R) (w 1)
  -- Step 1: Convexity at `t = 1/2` gives `H.diagonal (Ap ∪ Am) ≤ 2 * L + 1`.
  have hstep1 : H.diagonal (Ap ∪ Am) ≤ 2 * L + 1 := by
    let p : Fin 3 × Bool → W := fun ⟨a, _⟩ => T.scale 2 (w a)
    let q : Fin 3 × Bool → W := fun ⟨_, b⟩ => if b then T.scale (2 * L) up else T.scale (2 * L) um
    have hseg : ∀ x : Fin 3 × Bool,
        CATZero.segment hW (p x) (q x) (1 / 2) =
          if x.2 then srShift T hW up um L (w x.1) else srShift T hW up um (-L) (w x.1) := by
      rintro ⟨a, b⟩
      rw [T.segment_eq_add_scale hW _ _ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, T.scale_mul (by norm_num) (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num, T.scale_one]
      cases b <;> simp only [q, ↓reduceIte, Bool.false_eq_true, srShift, ztHP, ConeData.translate]
      · rw [if_neg (by linarith : ¬ 0 ≤ -L), neg_neg, T.scale_one,
          T.scale_mul (by norm_num) (by linarith), show (1 / 2 : ℝ) * (2 * L) = L by ring]
      · rw [if_pos hL0.le, T.scale_one,
          T.scale_mul (by norm_num) (by linarith), show (1 / 2 : ℝ) * (2 * L) = L by ring]
    have hconv := SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction H
      (SiteTensor.rawDiagonalJointConvexity ℚ) p (fun x => CATZero.segment hW (p x) (q x) (1 / 2)) q
      (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (fun x => by rw [dist_comm]; exact CATZero.segment_left hW (p x) (q x) (by norm_num))
      (fun x => CATZero.segment_right hW (p x) (q x) (by norm_num))
    rw [H.price_binaryDiagonal_eq, H.price_binaryDiagonal_eq, H.price_binaryDiagonal_eq] at hconv
    have himg_mid : Finset.univ.image (fun x => CATZero.segment hW (p x) (q x) (1 / 2)) = Ap ∪ Am := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, hseg, Finset.mem_union, Ap, Am,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, rfl⟩; cases b <;> fin_cases a <;> simp
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
        · exact ⟨⟨0, true⟩, rfl⟩
        · exact ⟨⟨1, true⟩, rfl⟩
        · exact ⟨⟨2, true⟩, rfl⟩
        · exact ⟨⟨0, false⟩, rfl⟩
        · exact ⟨⟨1, false⟩, rfl⟩
        · exact ⟨⟨2, false⟩, rfl⟩
    have himg_p : Finset.univ.image p = {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, p, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, _⟩, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl | rfl) <;> exact ⟨⟨_, true⟩, rfl⟩
    have himg_q : Finset.univ.image q = {T.scale (2 * L) up, T.scale (2 * L) um} := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, q, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, b⟩, rfl⟩; cases b <;> simp
      · rintro (rfl | rfl)
        · exact ⟨⟨0, true⟩, rfl⟩
        · exact ⟨⟨0, false⟩, rfl⟩
    have hdq : H.diagonal {T.scale (2 * L) up, T.scale (2 * L) um} = 4 * L := by
      rw [H.diagonal_pair]
      have hsq : dist (T.scale (2 * L) up) (T.scale (2 * L) um) ^ 2 = (4 * L) ^ 2 := by
        rw [T.dist_sq, T.normSq_scale (by linarith), T.normSq_scale (by linarith),
          T.pairing_scale (by linarith) (by linarith), hop.2, ← hop.1, hu1]; ring
      exact (pow_left_inj₀ dist_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    rw [himg_mid, himg_p, himg_q, hdq] at hconv
    linarith
  -- Step 2: Triangle bound + intersecting submodularity on `Ap ∪ {bm, bp'}`.
  have hstep2 : H.diagonal (Ap ∪ {bm, bp'}) ≤ 2 * L + R + 3 * Dmax / (2 * (R - z / 2)) := by
    have hdb : dist bm bp' = 2 * L + R := by
      have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw 1) (hw 1) (-L) (L + R)
      rw [dist_self] at h
      have hsq : dist bm bp' ^ 2 = (2 * L + R) ^ 2 := by linarith
      exact (pow_left_inj₀ dist_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    have htri : ∀ a : Fin 3,
        H.diagonal {bm, bp', srShift T hW up um L (w a)} ≤
          2 * L + R + Dmax / (2 * (R - z / 2)) := by
      intro a
      set δ := T.pairing up (w a) - T.pairing up (w 1)
      have hδ_le : |δ| ≤ z / 2 := by
        fin_cases a <;> simp only [δ, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · rw [hcoord.1, neg_div, abs_neg, abs_of_pos (by positivity)]
        · simp; positivity
        · rw [hcoord.2, abs_of_pos (by positivity)]
      have hda_le : dist (w a) (w 1) ^ 2 ≤ Dmax := by
        fin_cases a <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · exact (le_max_left _ _).trans (by linarith)
        · simp [dist_self]; positivity
        · exact (le_max_right _ _).trans (by linarith)
      have hu1_pos : 0 < 2 * L + δ := by linarith [(abs_le.mp hδ_le).1, hRz, hR2L]
      have hu2_pos : 0 < R - δ := by linarith [(abs_le.mp hδ_le).2, hRz]
      have hsq1 : dist (srShift T hW up um L (w a)) bm ≤ (2 * L + δ) + Dmax / (2 * (2 * L + δ)) := by
        have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw a) (hw 1) L (-L)
        have hle : dist (srShift T hW up um L (w a)) bm ^ 2 ≤ ((2 * L + δ) + Dmax / (2 * (2 * L + δ))) ^ 2 := by
          have hcross : 2 * (2 * L + δ) * (Dmax / (2 * (2 * L + δ))) = Dmax := by
            field_simp [hu1_pos.ne']
          have hsq_nn : 0 ≤ (Dmax / (2 * (2 * L + δ))) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg δ]
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hle
      have hsq2 : dist (srShift T hW up um L (w a)) bp' ≤ (R - δ) + Dmax / (2 * (R - δ)) := by
        have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw a) (hw 1) L (L + R)
        have hle : dist (srShift T hW up um L (w a)) bp' ^ 2 ≤ ((R - δ) + Dmax / (2 * (R - δ))) ^ 2 := by
          have hcross : 2 * (R - δ) * (Dmax / (2 * (R - δ))) = Dmax := by
            field_simp [hu2_pos.ne']
          have hsq_nn : 0 ≤ (Dmax / (2 * (R - δ))) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg δ]
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hle
      have hdiv1 : Dmax / (2 * (2 * L + δ)) ≤ Dmax / (2 * (R - z / 2)) :=
        div_le_div_of_nonneg_left hDmax.le (by positivity) (by linarith [(abs_le.mp hδ_le).1, hR2L])
      have hdiv2 : Dmax / (2 * (R - δ)) ≤ Dmax / (2 * (R - z / 2)) :=
        div_le_div_of_nonneg_left hDmax.le (by positivity) (by linarith [(abs_le.mp hδ_le).2])
      have ht := H.diagonal_triangle_le_half_perimeter bm bp' (srShift T hW up um L (w a))
      rw [hdb, dist_comm bp'] at ht
      linarith [ht, hsq1, hsq2, hdiv1, hdiv2]
    -- Combine the 3 triangles via intersecting submodularity on `{bm, bp'}`.
    set s0 := srShift T hW up um L (w 0)
    set s1 := srShift T hW up um L (w 1)
    set s2 := srShift T hW up um L (w 2)
    have hbase : H.diagonal {bm, bp'} = 2 * L + R := by rw [H.diagonal_pair, hdb]
    have hs1 : H.diagonal {bm, bp', s0, s1} + H.diagonal {bm, bp'} ≤
        H.diagonal {bm, bp', s0} + H.diagonal {bm, bp', s1} := by
      have hsub := H.intersectingSubmodular (A := {bm, bp', s0}) (B := {bm, bp', s1}) ⟨bm, by simp⟩
      have hu : ({bm, bp', s0} : Finset W) ∪ {bm, bp', s1} = {bm, bp', s0, s1} := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp,
               fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
      have hi : ({bm, bp'} : Finset W) ⊆ {bm, bp', s0} ∩ {bm, bp', s1} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      rw [hu] at hsub
      linarith [H.diagonal_mono hi]
    have hs2 : H.diagonal (Ap ∪ {bm, bp'}) + H.diagonal {bm, bp'} ≤
        H.diagonal {bm, bp', s0, s1} + H.diagonal {bm, bp', s2} := by
      have hsub := H.intersectingSubmodular (A := {bm, bp', s0, s1}) (B := {bm, bp', s2}) ⟨bm, by simp⟩
      have hu : ({bm, bp', s0, s1} : Finset W) ∪ {bm, bp', s2} = Ap ∪ {bm, bp'} := by
        ext x; simp only [Ap, s0, s1, s2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp,
               fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
      have hi : ({bm, bp'} : Finset W) ⊆ {bm, bp', s0, s1} ∩ {bm, bp', s2} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      rw [hu] at hsub
      linarith [H.diagonal_mono hi]
    have ht0 : H.diagonal {bm, bp', s0} ≤ 2 * L + R + Dmax / (2 * (R - z / 2)) := htri 0
    have ht1 : H.diagonal {bm, bp', s1} ≤ 2 * L + R + Dmax / (2 * (R - z / 2)) := htri 1
    have ht2 : H.diagonal {bm, bp', s2} ≤ 2 * L + R + Dmax / (2 * (R - z / 2)) := htri 2
    have h3d : 3 * (Dmax / (2 * (R - z / 2))) = 3 * Dmax / (2 * (R - z / 2)) := by ring
    linarith
  -- Step 3: Intersecting submodularity + monotonicity splits `Ap ∪ {bm}` and `Am ∪ {bp'}`.
  have hstep3 : H.diagonal {srShift T hW up um L (w 0), srShift T hW up um L (w 1),
        srShift T hW up um L (w 2), srShift T hW up um (L + -(2 * L)) (w 1)} +
      H.diagonal {srShift T hW up um (-L) (w 0), srShift T hW up um (-L) (w 1),
        srShift T hW up um (-L) (w 2), srShift T hW up um (-L + (2 * L + R)) (w 1)} ≤
      H.diagonal (Ap ∪ Am) + H.diagonal (Ap ∪ {bm, bp'}) := by
    have hsub := H.intersectingSubmodular (A := Ap ∪ Am) (B := Ap ∪ {bm, bp'})
      ⟨srShift T hW up um L (w 0), by simp [Ap]⟩
    have hbm_eq : srShift T hW up um (L + -(2 * L)) (w 1) = bm := by
      simp only [bm, show L + -(2 * L) = -L by ring]
    have hbp_eq : srShift T hW up um (-L + (2 * L + R)) (w 1) = bp' := by
      simp only [bp', show -L + (2 * L + R) = L + R by ring]
    rw [hbm_eq, hbp_eq]
    have h1 : ({srShift T hW up um L (w 0), srShift T hW up um L (w 1),
        srShift T hW up um L (w 2), bm} : Finset W) ⊆
        (Ap ∪ Am) ∩ (Ap ∪ {bm, bp'}) := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_union, Ap, Am, bm, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have h2 : ({srShift T hW up um (-L) (w 0), srShift T hW up um (-L) (w 1),
        srShift T hW up um (-L) (w 2), bp'} : Finset W) ⊆
        (Ap ∪ Am) ∪ (Ap ∪ {bm, bp'}) := by
      intro x hx
      simp only [Finset.mem_union, Ap, Am, bp', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    linarith [H.diagonal_mono h1, H.diagonal_mono h2]
  -- Step 4: Combine with `hmw1` and `hmw2`!
  have hlb1 := hmw1 L (-(2 * L))
  have hlb2 := hmw2 (-L) (2 * L + R)
  simp only [fLHS, fRHS]
  linarith

/-- **Pair bound for dominated triangles** (generalizes `sr_hemisphere_pair_bound`). -/
theorem sr2Hemi_pair
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {F G : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hF : Sr2HemiDom T hW H up um w z F) (hG : Sr2HemiDom T hW H up um w z G) :
    srHalfWidthPos {F 0, F 1, F 2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {G 0, G 1, G 2} (Finset.insert_nonempty _ _) ≤ 1 :=
  sr2Hemi_pair_core H hop hu1 w hw hscale2 hz hcoord _ _ _ _ _ _ hF.1 hG.1 hF.2.2.2 hG.2.2.2

/-- **Pair bound, side-length form**: `(Σl(F) + φ(F))/4 + (Σl(G) - φ(G))/4 ≤ 1`. -/
theorem sr2Hemi_pair_len
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {F G : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hF : Sr2HemiDom T hW H up um w z F) (hG : Sr2HemiDom T hW H up um w z G) :
    (sr2HemiL0 F + sr2HemiL1 F + sr2HemiL2 F +
        srPhi (sr2HemiL0 F) (sr2HemiL1 F) (sr2HemiL2 F) z) / 4 +
      (sr2HemiL0 G + sr2HemiL1 G + sr2HemiL2 G -
        srPhi (sr2HemiL0 G) (sr2HemiL1 G) (sr2HemiL2 G) z) / 4 ≤ 1 := by
  have h := sr2Hemi_pair H hop hu1 w hw hscale2 hz hcoord hF hG
  have hs1 := sr_halfWidth_add (F 0) (F 1) (F 2)
  have hd1 := sr_halfWidth_sub (F 0) (F 1) (F 2) hz hF.2.1 (by simp [hF.1]) hF.2.2.1
  have hs2 := sr_halfWidth_add (G 0) (G 1) (G 2)
  have hd2 := sr_halfWidth_sub (G 0) (G 1) (G 2) hz hG.2.1 (by simp [hG.1]) hG.2.2.1
  unfold sr2HemiL0 sr2HemiL1 sr2HemiL2
  linarith

/-- **Common `ζ` for all dominated triangles** (gaussian.md, Claim): one real `ζ` works for the
whole (possibly empty) collection of contacts dominated by the base, whatever further centers
were used to produce them. -/
theorem sr2Hemi_zeta
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2) :
    ∃ ζ : ℝ, ∀ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T hW H up um w z F →
      |srPhi (sr2HemiL0 F) (sr2HemiL1 F) (sr2HemiL2 F) z - ζ| ≤
        2 - (sr2HemiL0 F + sr2HemiL1 F + sr2HemiL2 F) := by
  by_cases hne : Nonempty {F : Fin 3 → EuclideanSpace ℝ (Fin 3) // Sr2HemiDom T hW H up um w z F}
  · obtain ⟨ζ, hζ⟩ := sr_zeta_of_hemisphere_pair
      (fun c : {F : Fin 3 → EuclideanSpace ℝ (Fin 3) // Sr2HemiDom T hW H up um w z F} => sr2HemiL0 c.1)
      (fun c => sr2HemiL1 c.1) (fun c => sr2HemiL2 c.1)
      (fun c => srPhi (sr2HemiL0 c.1) (sr2HemiL1 c.1) (sr2HemiL2 c.1) z)
      (fun c1 c2 => sr2Hemi_pair_len H hop hu1 w hw hscale2 hz hcoord c1.2 c2.2)
    exact ⟨ζ, fun F hF => hζ ⟨F, hF⟩⟩
  · exact ⟨0, fun F hF => absurd ⟨⟨F, hF⟩⟩ hne⟩

private theorem sr2Hemi_image_fin4 {α : Type*} (g : Fin 4 → α) :
    Finset.univ.image g = {g 0, g 1, g 2, g 3} := by
  ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- **Setup after a further logarithm**: at a parallel center `p`, the logged line
`ep/em = log p (shift_{±1} p)` is a unit opposite pair, the logged triple is parallel to it and has
the same horizontal coordinates. These are all the base hypotheses at the next level except
`hscale2`, which is not needed there. -/
theorem sr2Hemi_log_setup {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a)) {z : ℝ}
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {p : W} (hp : T.Parallel up um p) :
    (TangentCone.coneData hW p).Opposite (TangentCone.log hW p (srShift T hW up um 1 p))
        (TangentCone.log hW p (srShift T hW up um (-1) p)) ∧
      (TangentCone.coneData hW p).normSq (TangentCone.log hW p (srShift T hW up um 1 p)) = 1 ∧
      (∀ a, (TangentCone.coneData hW p).Parallel (TangentCone.log hW p (srShift T hW up um 1 p))
        (TangentCone.log hW p (srShift T hW up um (-1) p)) (TangentCone.log hW p (w a))) ∧
      ((TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 0)) -
        (TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 1)) = -z / 2 ∧
       (TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 2)) -
        (TangentCone.coneData hW p).pairing (TangentCone.log hW p (srShift T hW up um 1 p))
          (TangentCone.log hW p (w 1)) = z / 2) := by
  have h := fun a => sr_log_shift (hW := hW) hop hu1 hp (hw a)
  refine ⟨(h 0).1, (h 0).2.1, fun a => (h a).2.2.1, ?_, ?_⟩
  · have e0 := (h 0).2.2.2.1; have e1 := (h 1).2.2.2.1
    rw [e0, e1]; linarith [hcoord.1]
  · have e2 := (h 2).2.2.2.1; have e1 := (h 1).2.2.2.1
    rw [e2, e1]; linarith [hcoord.2]

/-- **Transfer through a further logarithm** (gaussian.md: "Every logarithm preserves the
horizontal differences …; price cannot increase under logarithms"): a triangle dominated by the
logged base data at a parallel center `p` is dominated by the original base data. -/
theorem sr2Hemi_dom_log {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a)) {p : W} (hp : T.Parallel up um p)
    (Hp : SpectralPlacementPrices ℚ (TangentCone hW p))
    (hHp : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → W),
      Hp.diagonal (Finset.univ.image fun a => TangentCone.log hW p (x a)) ≤
        H.diagonal (Finset.univ.image x))
    {z : ℝ} {F : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hF : Sr2HemiDom (TangentCone.coneData hW p) (TangentCone.catZero hW p) Hp
      (TangentCone.log hW p (srShift T hW up um 1 p))
      (TangentCone.log hW p (srShift T hW up um (-1) p))
      (fun a => TangentCone.log hW p (w a)) z F) :
    Sr2HemiDom T hW H up um w z F := by
  obtain ⟨h1, h0, h2, hmw⟩ := hF
  refine ⟨h1, h0, h2, fun σ δ => (hmw σ δ).trans ?_⟩
  have hl : ∀ a s, TangentCone.log hW p (srShift T hW up um s (w a)) =
      srShift (TangentCone.coneData hW p) (TangentCone.catZero hW p)
        (TangentCone.log hW p (srShift T hW up um 1 p))
        (TangentCone.log hW p (srShift T hW up um (-1) p)) s (TangentCone.log hW p (w a)) :=
    fun a s => (sr_log_shift (hW := hW) hop hu1 hp (hw a)).2.2.2.2 s
  simp only [← hl]
  have h4 := hHp ![srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
    srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)]
  rw [sr2Hemi_image_fin4, sr2Hemi_image_fin4] at h4
  simpa using h4

/-- **Chord contacts are dominated** (from `sr_contact_shifted_meanWidth`). -/
theorem sr2Hemi_dom_chord
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    {z : ℝ} (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l) :
    ∃ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T hW H up um w z F ∧
      sr2HemiL0 F = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1))
                         (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      sr2HemiL1 F = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                         (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      sr2HemiL2 F = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                         (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1)) := by
  obtain ⟨p0, p1, p2, hp0, hp1, hp2, hd12, hd02, hd01, hmw⟩ :=
    sr_contact_shifted_meanWidth H hop hu1 w hw hcoord hij hik hjk hl0 hl1 hf
  exact ⟨![p0, p1, p2], ⟨hp1, hp0, hp2, hmw⟩, hd12, hd02, hd01⟩

/-- **Second-route contacts** (cap.md §6): recentre at a parallel point `p` (e.g. a barycenter
in the second cone), take logarithms again, and take a chord contact of the logged triple at a
differentiability point. The resulting flat triangle is dominated by the ORIGINAL base data, so
it shares the `ζ` of `sr2Hemi_zeta` with the first-route contacts. -/
theorem sr2Hemi_dom_chord_log
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    {z : ℝ} (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {p : W} (hp : T.Parallel up um p)
    (Hp : SpectralPlacementPrices ℚ (TangentCone hW p))
    (hHp : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → W),
      Hp.diagonal (Finset.univ.image fun a => TangentCone.log hW p (x a)) ≤
        H.diagonal (Finset.univ.image x))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist (TangentCone.log hW p (w k))
      (CATZero.segment (TangentCone.catZero hW p) (TangentCone.log hW p (w i))
        (TangentCone.log hW p (w j)) μ) ^ 2) f' l) :
    let Q := CATZero.segment (TangentCone.catZero hW p) (TangentCone.log hW p (w i))
      (TangentCone.log hW p (w j)) l
    let lg := fun a => TangentCone.log (TangentCone.catZero hW p) Q (TangentCone.log hW p (w a))
    ∃ F : Fin 3 → EuclideanSpace ℝ (Fin 3), Sr2HemiDom T hW H up um w z F ∧
      sr2HemiL0 F = dist (lg 1) (lg 2) ∧ sr2HemiL1 F = dist (lg 0) (lg 2) ∧
      sr2HemiL2 F = dist (lg 0) (lg 1) := by
  intro Q lg
  obtain ⟨hopP, hu1P, hwP, hcoordP⟩ := sr2Hemi_log_setup (hW := hW) hop hu1 w hw hcoord hp
  obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord (T := TangentCone.coneData hW p)
    (hW := TangentCone.catZero hW p) Hp hopP hu1P (fun a => TangentCone.log hW p (w a)) hwP
    hcoordP hij hik hjk hl0 hl1 hf
  exact ⟨F, sr2Hemi_dom_log H hop hu1 w hw hp Hp hHp hF, h0, h1, h2⟩

/-- **Scaled triangle inequalities for any normalised flat triangle** (generalizes
`sr_contact_tri_ineq`): input to `sr_angular_relaxation`. -/
theorem sr2Hemi_tri_ineq (F : Fin 3 → EuclideanSpace ℝ (Fin 3)) {z : ℝ} (hz : 0 < z)
    (hp1_ : F 1 = 0) (hp0_ : F 0 0 = -z / 2) (hp2_ : F 2 0 = z / 2) :
    let l0 := sr2HemiL0 F
    let l1 := sr2HemiL1 F
    let l2 := sr2HemiL2 F
    z ≤ l1 ∧ ∀ τ ∈ Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
  intro l0 l1 l2
  set p0_ := F 0
  set p1_ := F 1
  set p2_ := F 2
  have hd12 : dist p1_ p2_ = l0 := rfl
  have hd02 : dist p0_ p2_ = l1 := rfl
  have hd01 : dist p0_ p1_ = l2 := rfl
  refine ⟨?_, fun τ hτ => ?_⟩
  · have h1 : |p2_ 0 - p0_ 0| ≤ ‖p2_ - p0_‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p2_ - p0_) (0 : Fin 3)
    rw [hp2_, hp0_, show z / 2 - -z / 2 = z by ring, abs_of_pos hz, ← dist_eq_norm, dist_comm] at h1
    exact h1.trans_eq hd02
  · have h1τ : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    let sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
      WithLp.toLp 2 ![Real.sqrt (1 - τ ^ 2) * u 0, u 1, u 2]
    have hdist_sc : ∀ u v : EuclideanSpace ℝ (Fin 3),
        dist (sc u) (sc v) ^ 2 = dist u v ^ 2 - τ ^ 2 * (u 0 - v 0) ^ 2 := fun u v => by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, sc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      rw [← mul_sub, mul_pow, Real.sq_sqrt h1τ]; ring
    have hdA : dist (sc p1_) (sc p2_) = Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sc, hd12, hp1_, hp2_]; congr 1; simp; ring
    have hdB : dist (sc p0_) (sc p1_) = Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sc, hd01, hp0_, hp1_]; congr 1; simp; ring
    have hdJ : dist (sc p0_) (sc p2_) = Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sc, hd02, hp0_, hp2_]; congr 1; ring
    rw [← hdA, ← hdB, ← hdJ]
    exact ⟨by rw [abs_le]; constructor <;> linarith [dist_triangle (sc p1_) (sc p0_) (sc p2_),
        dist_triangle (sc p1_) (sc p2_) (sc p0_), dist_comm (sc p0_) (sc p1_), dist_comm (sc p0_) (sc p2_)],
      by linarith [dist_triangle (sc p0_) (sc p1_) (sc p2_)]⟩

/-- Cone addition with a fixed second argument is `1`-Lipschitz (CAT(0) quadrilateral). -/
theorem sr2Hemi_add_lip {W : Type} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (x y z : W) : dist (T.add hW x z) (T.add hW y z) ≤ dist x y := by
  have hq := CATZero.quadrilateral hW x y z z
  have hs := T.radial_metric 2 2 (by norm_num) (by norm_num) (CATZero.mid hW x z) (CATZero.mid hW y z)
  have h4 : dist (T.add hW x z) (T.add hW y z) ^ 2 ≤ dist x y ^ 2 := by
    unfold ConeData.add; rw [hs]; rw [dist_self] at hq; rw [dist_comm z x] at hq; norm_num; nlinarith
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp h4

/-- **Recentring stays on the horizontal factor**: in a CAT(0) cone with a unit opposite pair
`(up, um)`, a weighted barycenter (global minimizer of `Σ mₐ d(·, vₐ)²`, `mₐ > 0`) of parallel
points is parallel. Proof: `R = translate um 1 ∘ translate up 1` is `1`-Lipschitz and fixes the
parallel set, so `R q` is again a minimizer, hence `R q = q` by strict convexity; the norm and
axis-pairing identities of the two translations then force `⟨up,q⟩ + ⟨um,q⟩ = 0`. -/
theorem sr2Hemi_bary_parallel {W : Type} [MetricSpace W] {T : ConeData W} (hW : CATZero W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → W) (hv : ∀ a, T.Parallel up um (v a))
    (m : ι → ℝ) (hm : ∀ a, 0 < m a) {q : W}
    (hq : ∀ y : W, ∑ a, m a * dist q (v a) ^ 2 ≤ ∑ a, m a * dist y (v a) ^ 2) :
    T.Parallel up um q := by
  set y := T.translate hW up 1 q
  set q' := T.translate hW um 1 y
  have hd : ∀ a, dist q' (v a) ≤ dist q (v a) := by
    intro a
    have hinv := T.translate_inverse hW hop (hv a) (t := 1) zero_le_one
    calc dist q' (v a) = dist (T.translate hW um 1 y)
          (T.translate hW um 1 (T.translate hW up 1 (v a))) := by rw [hinv]
      _ ≤ dist y (T.translate hW up 1 (v a)) := sr2Hemi_add_lip T hW _ _ _
      _ ≤ dist q (v a) := sr2Hemi_add_lip T hW _ _ _
  have hsum' : ∑ a, m a * dist q' (v a) ^ 2 ≤ ∑ a, m a * dist q (v a) ^ 2 :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hd a) 2) (hm a).le
  -- uniqueness of the minimizer via the CN inequality at the midpoint
  have hmid := hq (CATZero.mid hW q q')
  have hcn : ∑ a, m a * dist (CATZero.mid hW q q') (v a) ^ 2 ≤
      ∑ a, ((m a * dist q (v a) ^ 2 + m a * dist q' (v a) ^ 2) / 2 - m a * dist q q' ^ 2 / 4) :=
    Finset.sum_le_sum fun a _ => by
      have h := CATZero.mid_cn hW q q' (v a)
      rw [dist_comm (v a), dist_comm (v a), dist_comm (v a)] at h
      nlinarith [hm a]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hcn
  have hM : 0 < ∑ a, m a := Finset.sum_pos (fun a _ => hm a) Finset.univ_nonempty
  have hqq : dist q q' = 0 := by
    have : (∑ a, m a) * dist q q' ^ 2 ≤ 0 := by nlinarith
    have h2 : dist q q' ^ 2 ≤ 0 := by
      by_contra hc; rw [not_le] at hc; nlinarith [mul_pos hM hc]
    nlinarith [dist_nonneg (x := q) (y := q')]
  have hqe : q' = q := (dist_eq_zero.mp hqq).symm
  have hum1 : T.normSq um = 1 := by rw [← hop.1, hu1]
  have hn1 := T.normSq_translate hW up q (t := 1) zero_le_one
  have hn2 := T.normSq_translate hW um y (t := 1) zero_le_one
  have hax := T.pairing_translate_axis hW um y (t := 1) zero_le_one
  change T.normSq q' = _ at hn2
  change T.pairing um q' = _ at hax
  change T.normSq y = _ at hn1
  rw [hqe] at hn2 hax
  rw [hu1] at hn1; rw [hum1] at hn2 hax
  unfold ConeData.Parallel
  nlinarith

/-- **One `ζ` for both routes, in side-length form** (ready for use downstream): at the base level, the same
`ζ` controls (1) every chord contact of `w` in `W` and (2) every chord contact of `log p ∘ w` in
`TangentCone hW p`, for every parallel recentring point `p` (see `sr2Hemi_bary_parallel`) and every
tangent price `Hp` dominated by `H` (e.g. from `zt_logPrices`). Deeper chains: compose
`sr2Hemi_dom_log` and use `sr2Hemi_zeta` directly. -/
theorem sr2Hemi_zeta_routes
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2) :
    ∃ ζ : ℝ,
      (∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ (l f' : ℝ), 0 < l → l < 1 →
        HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l →
        let lg := fun a => TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w a)
        |srPhi (dist (lg 1) (lg 2)) (dist (lg 0) (lg 2)) (dist (lg 0) (lg 1)) z - ζ| ≤
          2 - (dist (lg 1) (lg 2) + dist (lg 0) (lg 2) + dist (lg 0) (lg 1))) ∧
      (∀ (p : W), T.Parallel up um p → ∀ (Hp : SpectralPlacementPrices ℚ (TangentCone hW p)),
        (∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → W),
          Hp.diagonal (Finset.univ.image fun a => TangentCone.log hW p (x a)) ≤
            H.diagonal (Finset.univ.image x)) →
        ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ (l f' : ℝ), 0 < l → l < 1 →
        HasDerivAt (fun μ => dist (TangentCone.log hW p (w k))
          (CATZero.segment (TangentCone.catZero hW p) (TangentCone.log hW p (w i))
            (TangentCone.log hW p (w j)) μ) ^ 2) f' l →
        let Q := CATZero.segment (TangentCone.catZero hW p) (TangentCone.log hW p (w i))
          (TangentCone.log hW p (w j)) l
        let lg := fun a => TangentCone.log (TangentCone.catZero hW p) Q (TangentCone.log hW p (w a))
        |srPhi (dist (lg 1) (lg 2)) (dist (lg 0) (lg 2)) (dist (lg 0) (lg 1)) z - ζ| ≤
          2 - (dist (lg 1) (lg 2) + dist (lg 0) (lg 2) + dist (lg 0) (lg 1))) := by
  obtain ⟨ζ, hζ⟩ := sr2Hemi_zeta H hop hu1 w hw hscale2 hz hcoord
  refine ⟨ζ, ?_, ?_⟩
  · intro i j k hij hik hjk l f' hl0 hl1 hf lg
    obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord H hop hu1 w hw hcoord hij hik hjk hl0 hl1 hf
    have := hζ F hF
    rw [h0, h1, h2] at this
    exact this
  · intro p hp Hp hHp i j k hij hik hjk l f' hl0 hl1 hf Q lg
    obtain ⟨F, hF, h0, h1, h2⟩ := sr2Hemi_dom_chord_log H hop hu1 w hw hcoord hp Hp hHp
      hij hik hjk hl0 hl1 hf
    have := hζ F hF
    rw [h0, h1, h2] at this
    exact this

end Sr2Hemi

end Modular
end APSPResearch
