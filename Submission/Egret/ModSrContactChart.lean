/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactChart of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGeom2
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — Parallel-Set Shifts, 3D Chart, & Barycenter Helpers (ModSrContactChart)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace

section ParallelChart

theorem sr_zt_logPrices_scale {K : Type*} [Field K] {X : Type} [MetricSpace X]
    (H : SpectralPlacementPrices K X) (hX : CATZero X) (o : X) :
    ∃ H' : SpectralPlacementPrices K (TangentCone hX o),
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        H'.diagonal (Finset.univ.image fun a => TangentCone.log hX o (x a)) ≤
          H.diagonal (Finset.univ.image x)) ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        H'.diagonal (Finset.univ.image fun a =>
          (TangentCone.coneData hX o).scale 2 (TangentCone.log hX o (x a))) ≤
          2 * H.diagonal (Finset.univ.image x)) := by
  let I := Finset (TangentCone hX o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
      dist (TangentCone.approxDist hX o (ztRep hX o p i.2) (ztRep hX o q i.2) k)
        (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) < TangentCone.shrink i.2 / 2 := by
    have hev (p q : TangentCone hX o) : ∀ᶠ k : ℕ in atTop,
        dist (TangentCone.approxDist hX o (ztRep hX o p i.2) (ztRep hX o q i.2) k)
          (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) < TangentCone.shrink i.2 / 2 :=
      (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto hX o _ _)) _
        (by have := TangentCone.shrink_pos i.2; positivity)
    exact ((eventually_ge_atTop i.2).and ((i.1.eventually_all).2
      (fun p _ => (i.1.eventually_all).2 (fun q _ => hev p q)))).exists
  choose k hk hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk hsnd
  let s : I → ℝ := fun i => TangentCone.shrink (k i)
  let f : I → TangentCone hX o → X := fun i p => TangentCone.atScale hX o (s i) (ztRep hX o p i.2)
  have hs : ∀ i, 0 < s i := fun i => TangentCone.shrink_pos _
  have hs0 : Tendsto s atTop (𝓝[>] 0) := TangentCone.shrink_tendsto.comp hkt
  have hd : ∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) atTop (𝓝 (dist p q)) := by
    intro p q; apply Metric.tendsto_nhds.2; intro ε hε
    have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
      hsnd).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
    have h1 := hdist i p (hi.1 (by simp)) q (hi.1 (by simp))
    have hnear := dist_dist_dist_le p q (ztRep hX o p i.2 : TangentCone hX o)
      (ztRep hX o q i.2 : TangentCone hX o)
    rw [UniformSpace.Completion.dist_eq] at hnear
    have h2 : dist (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) (dist p q) <
        TangentCone.shrink i.2 / 2 := by
      rw [dist_comm]; linarith [ztRep_dist hX o p i.2, ztRep_dist hX o q i.2]
    calc dist (dist (f i p) (f i q) / s i) (dist p q)
        ≤ dist (TangentCone.approxDist hX o (ztRep hX o p i.2) (ztRep hX o q i.2) (k i))
            (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) +
          dist (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) (dist p q) := dist_triangle _ _ _
      _ < TangentCone.shrink i.2 / 2 + TangentCone.shrink i.2 / 2 := add_lt_add h1 h2
      _ = TangentCone.shrink i.2 := by ring
      _ < ε := he
  let u := Ultrafilter.of (atTop : Filter I)
  have hu : (u : Filter I) ≤ atTop := Ultrafilter.of_le atTop
  have hd' : ∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) (u : Filter _) (𝓝 (dist p q)) :=
    fun p q => (hd p q).mono_left hu
  have hbound : ∀ (α : NNReal) (hα : 0 < (α : ℝ)),
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        (H.blowup u s hs f (TangentCone.vertex hX o) hd').diagonal
          (Finset.univ.image fun a => (TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a))) ≤
        (α : ℝ) * H.diagonal (Finset.univ.image x) := by
    intro α hα ι _ _ x
    set D := SiteTensor.Raw.diagonal ι K (Fin 2)
    rw [← SpectralPlacementPrices.price_binaryDiagonal_eq,
      ← SpectralPlacementPrices.price_binaryDiagonal_eq]
    have hlim := SpectralPlacementPrices.tendsto_blowupFamily_price (fun _ => H) u s hs f
      (TangentCone.vertex hX o) hd' D (fun a =>
        (TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))
    have hlogα : ∀ y : X, Tendsto (fun i =>
        dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o y)))
          (CATZero.segment hX o y ((α : ℝ) * s i)) / s i) atTop (𝓝 0) := by
      intro y
      let ry : TangentRay hX o := TangentRay.scale hX o α (TangentRay.log hX o y)
      have hry : (ry : TangentCone hX o) = (TangentCone.coneData hX o).scale α (TangentCone.log hX o y) := by
        change ((TangentRay.scale hX o α (TangentRay.log hX o y) : TangentRay hX o) : TangentCone hX o) =
          TangentCone.scaleN hX o ((α : ℝ).toNNReal) (TangentCone.log hX o y)
        rw [Real.toNNReal_coe, TangentCone.log, TangentCone.scaleN_coe]
      have hrep : ∀ n, ztRep hX o ((TangentCone.coneData hX o).scale α (TangentCone.log hX o y)) n =
          (⟨ry, hry⟩ : ∃ r : TangentRay hX o, (r : TangentCone hX o) = _).choose := fun n => by
        unfold ztRep; split_ifs with hp
        · rfl
        · exact absurd ⟨ry, hry⟩ hp
      set R := (⟨ry, hry⟩ : ∃ r : TangentRay hX o, (r : TangentCone hX o) = _).choose
      have hRs : (R : TangentCone hX o) = (ry : TangentCone hX o) :=
        (⟨ry, hry⟩ : ∃ r : TangentRay hX o, (r : TangentCone hX o) = _).choose_spec.trans hry.symm
      have hlim0 := (TangentCone.approxDist_tendsto hX o R ry).comp hkt
      have h0 : dist R ry = 0 := by rw [← UniformSpace.Completion.dist_eq, hRs]; exact dist_self _
      rw [h0] at hlim0
      refine hlim0.congr' ?_
      have hev : ∀ᶠ i in (atTop : Filter I), (α : ℝ) * s i ≤ 1 := by
        have h1 : Tendsto (fun i => (α : ℝ) * s i) atTop (𝓝 0) := by
          simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs0).const_mul (α : ℝ)
        exact h1.eventually (ge_mem_nhds zero_lt_one)
      filter_upwards [hev] with i hi
      simp only [Function.comp_apply, TangentCone.approxDist, f, s, hrep, TangentCone.atScale,
        ry, TangentRay.scale, TangentRay.log, mul_one]
      rw [mul_comm (TangentCone.shrink (k i)) (α : ℝ)]
    have hg : Tendsto (fun i => (α : ℝ) * H.price D x + ∑ a,
        dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a))))
          (CATZero.segment hX o (x a) ((α : ℝ) * s i)) / s i) (u : Filter _)
        (𝓝 ((α : ℝ) * H.price D x + 0)) := by
      apply tendsto_const_nhds.add
      rw [show (0 : ℝ) = ∑ _a : ι, (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun a _ => (hlogα (x a)).mono_left hu
    rw [add_zero] at hg
    refine le_of_tendsto_of_tendsto hlim hg ?_
    have hev : ∀ᶠ i in (atTop : Filter I), (α : ℝ) * s i ≤ 1 := by
      have h1 : Tendsto (fun i => (α : ℝ) * s i) atTop (𝓝 0) := by
        simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs0).const_mul (α : ℝ)
      exact h1.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [hu hev] with i hi
    have hsi := hs i
    set seg := fun a => CATZero.segment hX o (x a) ((α : ℝ) * s i)
    have hst : (α : ℝ) * s i ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hi⟩
    have hconv := SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction H
      (SiteTensor.rawDiagonalJointConvexity K) (fun _ => o) seg x ((α : ℝ) * s i) hst
      (fun a => by simp only [seg]; rw [dist_comm]; exact CATZero.segment_left hX o (x a) hst)
      (fun a => CATZero.segment_right hX o (x a) hst)
    rw [H.collapsed, mul_zero, zero_add] at hconv
    have htr := H.diagonal_transport (fun a =>
      f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))) seg
    rw [← H.price_binaryDiagonal_eq, ← H.price_binaryDiagonal_eq, Real.dist_eq] at htr
    have htr' := (le_abs_self _).trans htr
    change H.price D (fun a => f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))) / s i ≤ _
    rw [div_le_iff₀ hsi, add_mul, Finset.sum_mul]
    have hsum : ∑ a, dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a))))
        (seg a) / s i * s i =
        ∑ a, dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))) (seg a) :=
      Finset.sum_congr rfl fun a _ => div_mul_cancel₀ _ hsi.ne'
    rw [hsum]; nlinarith
  refine ⟨H.blowup u s hs f (TangentCone.vertex hX o) hd', ?_, ?_⟩
  · intro ι _ _ x
    have h := hbound 1 (by norm_num) x
    simpa [(TangentCone.coneData hX o).scale_one] using h
  · intro ι _ _ x
    simpa using hbound 2 (by norm_num) x

/-- Shift along a unit opposite axis `(up, um)` in a CAT(0) cone. -/
noncomputable def srShift {W : Type*} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (up um : W) (σ : ℝ) (x : W) : W :=
  ztHP T hW up um x σ 1

theorem sr_parallel_add {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hx : T.Parallel up um x) (hy : T.Parallel up um y) :
    T.Parallel up um (T.add hW x y) ∧
      T.pairing up (T.add hW x y) = T.pairing up x + T.pairing up y := by
  have h1 := T.pairing_add hW up x y
  have h2 := T.pairing_add hW um x y
  have h3 := T.opposite_pairing hW hop (T.add hW x y)
  unfold ConeData.Parallel at hx hy ⊢
  exact ⟨by linarith, by linarith⟩

theorem sr_parallel_segment {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hx : T.Parallel up um x) (hy : T.Parallel up um y)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    T.Parallel up um (CATZero.segment hW x y l) ∧
      T.pairing up (CATZero.segment hW x y l) = (1 - l) * T.pairing up x + l * T.pairing up y := by
  rw [T.segment_eq_add_scale hW x y hl]
  have h1 := sr_parallel_add (hW := hW) hop (T.parallel_scale hx (sub_nonneg.mpr hl.2))
    (T.parallel_scale hy hl.1)
  rw [T.pairing_scale_right (sub_nonneg.mpr hl.2), T.pairing_scale_right hl.1] at h1
  exact h1

theorem sr_shift_zero {W : Type*} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (up um x : W) : srShift T hW up um 0 x = x := by
  unfold srShift ztHP ConeData.translate
  rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h), T.scale_zero, T.scale_one]
  exact T.add_vertex hW x

theorem sr_parallel_shift {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1) (hx : T.Parallel up um x)
    (σ : ℝ) :
    T.Parallel up um (srShift T hW up um σ x) ∧
      T.pairing up (srShift T hW up um σ x) = T.pairing up x + σ := by
  unfold srShift ztHP
  rw [T.scale_one]
  split_ifs with hσ
  · refine ⟨T.parallel_translate hW hop hx hσ, ?_⟩
    rw [T.pairing_translate_axis hW up x hσ, hu1]; ring
  · have hσ' : 0 ≤ -σ := by linarith
    refine ⟨(T.parallel_translate hW hop.symm hx.symm hσ').symm, ?_⟩
    have hpar := (T.parallel_translate hW hop.symm hx.symm hσ').symm
    have hdm := T.pairing_translate_axis hW um x hσ'
    rw [← hop.1, hu1] at hdm
    unfold ConeData.Parallel at hx hpar
    linarith [T.pairing_comm (T.translate hW um (-σ) x) um, T.pairing_comm x um]

theorem sr_shift_dist_sq {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hx : T.Parallel up um x) (hy : T.Parallel up um y) (σ σ' : ℝ) :
    dist (srShift T hW up um σ x) (srShift T hW up um σ' y) ^ 2 =
      dist x y ^ 2 + 2 * (σ - σ') * (T.pairing up x - T.pairing up y) + (σ - σ') ^ 2 := by
  have hp : ∀ {a b : W}, T.Parallel up um a → T.Parallel up um b → ∀ s s',
      T.pairing (srShift T hW up um s a) (srShift T hW up um s' b) =
        T.pairing a b + s * T.pairing up b + s' * T.pairing up a + s * s' := by
    intro a b ha hb s s'
    unfold srShift ztHP; rw [T.scale_one, T.scale_one]
    have hnd : T.normSq um = 1 := by rw [← hop.1, hu1]
    have hda : T.pairing um a = -T.pairing up a := by unfold ConeData.Parallel at ha; linarith
    have hdb : T.pairing um b = -T.pairing up b := by unfold ConeData.Parallel at hb; linarith
    rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 s' with hs' | hs'
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h), ite_eq_left_iff.mpr (fun h => absurd hs' h),
        T.pairing_translates_same hW hop ha hb hs hs', hu1]; ring
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h), ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs')),
        T.pairing_translates_opposite hW hop ha hb hs (by linarith), hu1]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs)), ite_eq_left_iff.mpr (fun h => absurd hs' h),
        T.pairing_comm, T.pairing_translates_opposite hW hop hb ha hs' (by linarith),
        T.pairing_comm b a, hu1]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs)),
        ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs')),
        T.pairing_translates_same hW hop.symm ha.symm hb.symm (by linarith) (by linarith),
        hnd, hda, hdb]; ring
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, hp hx hy σ σ', hp hx hx σ σ, hp hy hy σ' σ',
    T.pairing_self, T.pairing_self, T.dist_sq]; ring

theorem sr_shift_add {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1) (hx : T.Parallel up um x)
    (σ τ : ℝ) :
    srShift T hW up um σ (srShift T hW up um τ x) = srShift T hW up um (σ + τ) x := by
  have h1 := sr_parallel_shift (hW := hW) hop hu1 hx τ
  have h2 := sr_shift_dist_sq (hW := hW) hop hu1 h1.1 hx σ (σ + τ)
  have h3 := sr_shift_dist_sq (hW := hW) hop hu1 hx hx τ 0
  rw [sr_shift_zero, dist_self] at h3
  rw [h1.2] at h2
  have hzero : dist (srShift T hW up um σ (srShift T hW up um τ x)) (srShift T hW up um (σ + τ) x) ^ 2 = 0 := by
    nlinarith [h2, h3]
  have hnn : 0 ≤ dist (srShift T hW up um σ (srShift T hW up um τ x)) (srShift T hW up um (σ + τ) x) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

/-- Taking `log` at `p ∈ Parallel up um` preserves the radial line and commutes with `srShift`. -/
theorem sr_log_shift {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um p q : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hp : T.Parallel up um p) (hq : T.Parallel up um q) :
    let Tp := TangentCone.coneData hW p
    let hWp := TangentCone.catZero hW p
    let ep := TangentCone.log hW p (srShift T hW up um 1 p)
    let em := TangentCone.log hW p (srShift T hW up um (-1) p)
    Tp.Opposite ep em ∧ Tp.normSq ep = 1 ∧
    Tp.Parallel ep em (TangentCone.log hW p q) ∧
    Tp.pairing ep (TangentCone.log hW p q) = T.pairing up q - T.pairing up p ∧
    ∀ σ : ℝ, TangentCone.log hW p (srShift T hW up um σ q) =
      srShift Tp hWp ep em σ (TangentCone.log hW p q) := by
  intro Tp hWp ep em
  set p1 := srShift T hW up um 1 p
  set pm1 := srShift T hW up um (-1) p
  have h0 : srShift T hW up um 0 p = p := sr_shift_zero T hW up um p
  have hd1 : dist p1 p = 1 := by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hp 1 0; rw [h0, dist_self] at h
    nlinarith [dist_nonneg (x := p1) (y := p)]
  have hdm1 : dist pm1 p = 1 := by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hp (-1) 0; rw [h0, dist_self] at h
    nlinarith [dist_nonneg (x := pm1) (y := p)]
  have hd12 : dist p1 pm1 = 2 := by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hp 1 (-1); rw [dist_self] at h
    nlinarith [dist_nonneg (x := p1) (y := pm1)]
  have hmid : CATZero.mid hW p1 pm1 = p := by
    symm; exact CATZero.eq_segment_of_dist hW (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by rw [hd1, hd12]; norm_num) (by rw [dist_comm, hdm1, hd12]; norm_num)
  have hop' : Tp.Opposite ep em := by
    have := TangentCone.opposite_mid_logs hW p1 pm1; rwa [hmid] at this
  have hne : Tp.normSq ep = 1 := by rw [TangentCone.normSq_log, dist_comm, hd1]; norm_num
  have hmid_eq : ∀ x : W, T.Parallel up um x →
      dist x (CATZero.mid hW p1 pm1) ^ 2 = (dist x p1 ^ 2 + dist x pm1 ^ 2) / 2 - dist p1 pm1 ^ 2 / 4 := by
    intro x hx; rw [hmid, hd12]
    have ha := sr_shift_dist_sq (hW := hW) hop hu1 hx hp 0 1; rw [sr_shift_zero] at ha
    have hb := sr_shift_dist_sq (hW := hW) hop hu1 hx hp 0 (-1); rw [sr_shift_zero] at hb
    linarith
  have hpar_all : ∀ x : W, T.Parallel up um x →
      Tp.Parallel ep em (TangentCone.log hW p x) ∧
      Tp.pairing ep (TangentCone.log hW p x) = T.pairing up x - T.pairing up p := by
    intro x hx
    have hm := TangentCone.midpoint_equality_parallel hW x p1 pm1 (hmid_eq x hx)
    rw [hmid] at hm
    refine ⟨hm.1, ?_⟩
    have ha := sr_shift_dist_sq (hW := hW) hop hu1 hx hp 0 1; rw [sr_shift_zero] at ha
    change (Tp.normSq ep + Tp.normSq (TangentCone.log hW p x) - dist ep (TangentCone.log hW p x) ^ 2) / 2 = _
    rw [hne, TangentCone.normSq_log, dist_comm ep, hm.2.1, dist_comm p x]
    linarith
  have ⟨hparq, hpairq⟩ := hpar_all q hq
  refine ⟨hop', hne, hparq, hpairq, fun σ => ?_⟩
  have hlog_ray : ∀ s : ℝ, 0 ≤ s →
      TangentCone.log hW p (srShift T hW up um s p) = Tp.scale s ep ∧
      TangentCone.log hW p (srShift T hW up um (-s) p) = Tp.scale s em := by
    intro s hs
    have hcase : ∀ (u v : W) (hopuv : T.Opposite u v) (hu : T.normSq u = 1)
        (hpuv : T.Parallel u v p),
        TangentCone.log hW p (srShift T hW u v s p) =
          Tp.scale s (TangentCone.log hW p (srShift T hW u v 1 p)) := by
      intro u v hopuv hu hpuv
      have hp0 : srShift T hW u v 0 p = p := sr_shift_zero T hW u v p
      have hds : ∀ a b : ℝ, dist (srShift T hW u v a p) (srShift T hW u v b p) = |a - b| := fun a b => by
        have h := sr_shift_dist_sq (hW := hW) hopuv hu hpuv hpuv a b; rw [dist_self] at h
        have hsq : dist (srShift T hW u v a p) (srShift T hW u v b p) ^ 2 = |a - b| ^ 2 := by
          rw [sq_abs]; linarith
        exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) (by norm_num : 2 ≠ 0)).mp hsq
      have hd0 : ∀ a : ℝ, dist p (srShift T hW u v a p) = |a| := fun a => by
        simpa [hp0] using hds 0 a
      rcases le_or_gt s 1 with hs1 | hs1
      · have hseg : srShift T hW u v s p = CATZero.segment hW p (srShift T hW u v 1 p) s :=
          CATZero.eq_segment_of_dist hW (x := p) (y := srShift T hW u v 1 p) ⟨hs, hs1⟩
            (by rw [hd0 s, hd0 1, abs_of_nonneg hs, abs_one, mul_one])
            (by rw [hds s 1, hd0 1, abs_one, mul_one, abs_of_nonpos (by linarith)]; ring)
        rw [hseg, TangentCone.log_radial hW p _ ⟨hs, hs1⟩]
      · have hseg : srShift T hW u v 1 p = CATZero.segment hW p (srShift T hW u v s p) (1 / s) := by
          have hs0 : 0 < s := by linarith
          exact CATZero.eq_segment_of_dist hW (x := p) (y := srShift T hW u v s p)
            ⟨by positivity, (div_le_one hs0).mpr hs1.le⟩
            (by rw [hd0 1, hd0 s, abs_of_pos hs0, abs_one]; field_simp)
            (by rw [hds 1 s, hd0 s, abs_of_pos hs0, abs_of_nonpos (by linarith)]; field_simp; ring)
        have hl := TangentCone.log_radial hW p (srShift T hW u v s p)
          ⟨by positivity, (div_le_one (by linarith : 0 < s)).mpr hs1.le⟩
        rw [← hseg] at hl
        rw [hl, Tp.scale_mul hs (by positivity), show s * (1 / s) = 1 by field_simp [show s ≠ 0 by linarith],
          Tp.scale_one]
    refine ⟨hcase up um hop hu1 hp, ?_⟩
    have h1 := hcase um up hop.symm (by rw [← hop.1, hu1]) hp.symm
    have hsym : ∀ r : ℝ, 0 ≤ r → srShift T hW um up r p = srShift T hW up um (-r) p := fun r hr => by
      rcases eq_or_lt_of_le hr with rfl | hr0
      · rw [neg_zero, sr_shift_zero, sr_shift_zero]
      · unfold srShift ztHP
        rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
          ite_eq_right_iff.mpr (fun h => absurd h (show ¬ 0 ≤ -r by linarith)), neg_neg]
    rw [hsym s hs, hsym 1 zero_le_one] at h1; exact h1
  -- Now prove `log p (shift σ q) = shift_p σ (log p q)` via `Tp.pairing_add`.
  have hmain : ∀ (s : ℝ) (hs : 0 ≤ s) (a b : W) (ha : T.Parallel up um a) (hb : T.Parallel up um b)
      (ea : TangentCone hW p),
      ea = TangentCone.log hW p (srShift T hW up um 1 p) ∨ ea = TangentCone.log hW p (srShift T hW up um (-1) p) →
      (ea = ep → a = srShift T hW up um s q ∧ b = srShift T hW up um s p) →
      (ea = em → a = srShift T hW up um (-s) q ∧ b = srShift T hW up um (-s) p) →
      TangentCone.log hW p a = Tp.translate hWp ea s (TangentCone.log hW p q) := by
    intro s hs a b _ _ ea hea he1 he2
    have hq0 : srShift T hW up um 0 q = q := sr_shift_zero T hW up um q
    set X := TangentCone.log hW p a
    set A := Tp.scale s ea
    set B := TangentCone.log hW p q
    set Y := Tp.translate hWp ea s B
    have hpar_pair : ∀ (sgn : ℝ), (sgn = 1 ∧ ea = ep ∧ a = srShift T hW up um s q ∧ b = srShift T hW up um s p) ∨
        (sgn = -1 ∧ ea = em ∧ a = srShift T hW up um (-s) q ∧ b = srShift T hW up um (-s) p) →
        X = Y := by
      intro sgn hcase
      have hA_eq : A = TangentCone.log hW p b := by
        rcases hcase with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
        · exact (hlog_ray s hs).1.symm
        · exact (hlog_ray s hs).2.symm
      have hne_ea : Tp.normSq ea = 1 := by
        rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
        · exact hne
        · rw [← hop'.1, hne]
      have hpair_eaB : Tp.pairing ea B = sgn * (T.pairing up q - T.pairing up p) := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
        · rw [one_mul]; exact hpairq
        · unfold ConeData.Parallel at hparq; linarith
      have hnX : Tp.normSq X = dist p q ^ 2 + 2 * (sgn * s) * (T.pairing up q - T.pairing up p) + s ^ 2 := by
        rw [TangentCone.normSq_log]
        rcases hcase with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hq 0 s; rw [h0] at h; linarith
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hq 0 (-s); rw [h0] at h; linarith
      have hnY : Tp.normSq Y = Tp.normSq X := by
        rw [Tp.normSq_translate hWp ea B hs, TangentCone.normSq_log, hne_ea, hpair_eaB, hnX]; ring
      have hdXA : dist X A ≤ dist p q := by
        rw [hA_eq]; refine (TangentCone.dist_log_le hW p a b).trans_eq ?_
        rcases hcase with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hp s s
          have hsq : dist (srShift T hW up um s q) (srShift T hW up um s p) ^ 2 = dist p q ^ 2 := by
            rw [dist_comm p q]; linarith
          exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hp (-s) (-s)
          have hsq : dist (srShift T hW up um (-s) q) (srShift T hW up um (-s) p) ^ 2 = dist p q ^ 2 := by
            rw [dist_comm p q]; linarith
          exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
      have hdXB : dist X B ≤ s := by
        refine (TangentCone.dist_log_le hW p a q).trans_eq ?_
        rcases hcase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hq s 0; rw [hq0, dist_self] at h
          have hsq : dist (srShift T hW up um s q) q ^ 2 = s ^ 2 := by linarith
          exact (pow_left_inj₀ dist_nonneg hs (by norm_num : 2 ≠ 0)).mp hsq
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hq (-s) 0; rw [hq0, dist_self] at h
          have hsq : dist (srShift T hW up um (-s) q) q ^ 2 = s ^ 2 := by linarith
          exact (pow_left_inj₀ dist_nonneg hs (by norm_num : 2 ≠ 0)).mp hsq
      have hnA : Tp.normSq A = s ^ 2 := by rw [Tp.normSq_scale hs, hne_ea, mul_one]
      have hnB : Tp.normSq B = dist p q ^ 2 := TangentCone.normSq_log hW p q
      have hpXA : s ^ 2 + (sgn * s) * (T.pairing up q - T.pairing up p) ≤ Tp.pairing X A := by
        change _ ≤ (Tp.normSq X + Tp.normSq A - dist X A ^ 2) / 2; rw [hnX, hnA]
        have hsq : dist X A ^ 2 ≤ dist p q ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := X) (y := A), dist_nonneg (x := p) (y := q)]) hdXA
        linarith
      have hpXB : dist p q ^ 2 + (sgn * s) * (T.pairing up q - T.pairing up p) ≤ Tp.pairing X B := by
        change _ ≤ (Tp.normSq X + Tp.normSq B - dist X B ^ 2) / 2; rw [hnX, hnB]
        have hsq : dist X B ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := X) (y := B)]) hdXB
        linarith
      have hpXY : Tp.normSq X ≤ Tp.pairing X Y := by
        have hadd := Tp.pairing_add hWp X B A
        change Tp.pairing X B + Tp.pairing X A ≤ Tp.pairing X Y at hadd
        linarith
      have hdist0 : dist X Y ^ 2 ≤ 0 := by rw [Tp.dist_sq, hnY]; linarith
      exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := X) (y := Y)])
    rcases hea with rfl | rfl
    · exact hpar_pair 1 (Or.inl ⟨rfl, rfl, he1 rfl⟩)
    · exact hpar_pair (-1) (Or.inr ⟨rfl, rfl, he2 rfl⟩)
  change TangentCone.log hW p (srShift T hW up um σ q) =
    if 0 ≤ σ then Tp.translate hWp ep σ (Tp.scale 1 (TangentCone.log hW p q))
    else Tp.translate hWp em (-σ) (Tp.scale 1 (TangentCone.log hW p q))
  rw [Tp.scale_one]
  split_ifs with hσ
  · exact hmain σ hσ _ _ (sr_parallel_shift (hW := hW) hop hu1 hq σ).1 (sr_parallel_shift (hW := hW) hop hu1 hp σ).1
      ep (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (fun h => by
        exfalso; have := congrArg (Tp.pairing ep) h
        rw [Tp.pairing_self, hop'.2, hne] at this; linarith)
  · exact hmain (-σ) (by linarith) _ _ (sr_parallel_shift (hW := hW) hop hu1 hq σ).1 (sr_parallel_shift (hW := hW) hop hu1 hp σ).1
      em (Or.inr rfl) (fun h => by
        exfalso; have := congrArg (Tp.pairing ep) h.symm
        rw [Tp.pairing_self, hop'.2, hne] at this; linarith) (fun _ => ⟨by simp, by simp⟩)

/-- Explicit 3D Euclidean chart coordinates for `sr_chart3D`. -/
noncomputable def srChartL (pc px nc' pxc' nx' σ τ r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ + τ * pc + r * px, (ztL nc' pxc' nx' τ r).re, (ztL nc' pxc' nx' τ r).im]

/-- **3D Euclidean chart** for a parallel flat half-plane shifted along a unit opposite axis
`(ep, em)`: maps `(σ, τ, r) ↦ srShift ep em σ (ztHP c d x τ r)` isometrically from a convex
subset of `ℝ³`, with explicit coordinates `srChartL`. -/
theorem sr_chart3D {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {ep em c d x : W} (hopE : T.Opposite ep em) (he1 : T.normSq ep = 1)
    (hopC : T.Opposite c d) (hparX : T.Parallel c d x)
    (hcE : T.Parallel ep em c) (hdE : T.Parallel ep em d) (hxE : T.Parallel ep em x) :
    let pc := T.pairing ep c
    let px := T.pairing ep x
    let nc' := T.normSq c - pc ^ 2
    let nx' := T.normSq x - px ^ 2
    let pxc' := T.pairing c x - pc * px
    let L := srChartL pc px nc' pxc' nx'
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3))) (e : EuclideanSpace ℝ (Fin 3) → W),
      Convex ℝ C ∧
      (∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) ∧
      ∀ σ τ r : ℝ, 0 ≤ r →
        L σ τ r ∈ C ∧
        e (L σ τ r) = srShift T hW ep em σ (ztHP T hW c d x τ r) ∧
        (L σ τ r) 0 = σ + τ * pc + r * px ∧
        L σ τ r = L 0 τ r + σ • EuclideanSpace.single 0 1 := by
  intro pc px nc' nx' pxc' L
  have hparHP : ∀ τ r, 0 ≤ r →
      T.Parallel ep em (ztHP T hW c d x τ r) ∧
      T.pairing ep (ztHP T hW c d x τ r) = τ * pc + r * px := by
    intro τ r hr
    unfold ztHP ConeData.translate
    split_ifs with hτ
    · have h := sr_parallel_add (hW := hW) hopE (T.parallel_scale hxE hr) (T.parallel_scale hcE hτ)
      rw [T.pairing_scale_right hr, T.pairing_scale_right hτ] at h
      exact ⟨h.1, by linarith [h.2]⟩
    · have hτ' : 0 ≤ -τ := by linarith
      have h := sr_parallel_add (hW := hW) hopE (T.parallel_scale hxE hr) (T.parallel_scale hdE hτ')
      rw [T.pairing_scale_right hr, T.pairing_scale_right hτ'] at h
      have hdp : T.pairing ep d = -pc := by
        have h0 := sr_parallel_add (hW := hW) hopE hcE hdE
        have hcd0 : T.add hW c d = T.vertex := by
          apply dist_eq_zero.mp; rw [dist_comm]
          have hns := T.normSq_add hW c d
          rw [hopC.2, ← hopC.1] at hns
          unfold ConeData.normSq at hns
          nlinarith [dist_nonneg (x := T.vertex) (y := T.add hW c d)]
        have hpv : T.pairing ep T.vertex = 0 := by
          unfold ConeData.pairing ConeData.normSq; simp [dist_self, dist_comm]
        rw [hcd0, hpv] at h0; linarith
      rw [hdp] at h; exact ⟨h.1, by linarith [h.2]⟩
  have hdist_all : ∀ σ τ r σ' τ' r', 0 ≤ r → 0 ≤ r' →
      dist (srShift T hW ep em σ (ztHP T hW c d x τ r))
        (srShift T hW ep em σ' (ztHP T hW c d x τ' r')) ^ 2 =
      ((σ - σ') + (τ - τ') * pc + (r - r') * px) ^ 2 +
        (r - r') ^ 2 * nx' + 2 * (τ - τ') * (r - r') * pxc' + (τ - τ') ^ 2 * nc' := by
    intro σ τ r σ' τ' r' hr hr'
    have h1 := hparHP τ r hr; have h2 := hparHP τ' r' hr'
    rw [sr_shift_dist_sq hopE he1 h1.1 h2.1, h1.2, h2.2, zt_dist_HP hopC hparX hr hr']
    simp only [nc', nx', pxc']; ring
  have hnc' : 0 ≤ nc' := by
    have := zt_pairing_sq_le (T := T) ep c; rw [he1, one_mul] at this; linarith
  have hnx' : 0 ≤ nx' := by
    have := zt_pairing_sq_le (T := T) ep x; rw [he1, one_mul] at this; linarith
  have hcs' : pxc' ^ 2 ≤ nc' * nx' := by
    have hq : ∀ a b : ℝ, 0 ≤ b → 0 ≤ b ^ 2 * nx' + 2 * a * b * pxc' + a ^ 2 * nc' := fun a b hb => by
      have h := hdist_all (-(a * pc + b * px)) a b 0 0 0 hb le_rfl
      have hnn : 0 ≤ dist (srShift T hW ep em (-(a * pc + b * px)) (ztHP T hW c d x a b))
          (srShift T hW ep em 0 (ztHP T hW c d x 0 0)) ^ 2 := sq_nonneg _
      linarith
    rcases eq_or_lt_of_le hnc' with h0 | hpos
    · have hq1 := hq (-pxc') 1 zero_le_one
      have hq2 := hq pxc' 1 zero_le_one
      have hq3 : ∀ k : ℝ, 0 ≤ nx' + 2 * k * pxc' := fun k => by
        have := hq k 1 zero_le_one; rw [← h0] at this; linarith
      by_contra hne
      have hp0 : pxc' ≠ 0 := fun hp => hne (by rw [hp, ← h0]; norm_num)
      have := hq3 (-(nx' + 1) / (2 * pxc'))
      have : 2 * (-(nx' + 1) / (2 * pxc')) * pxc' = -(nx' + 1) := by field_simp [hp0]
      linarith
    · have := hq (-pxc') nc' hnc'
      nlinarith
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∃ σ τ r, 0 ≤ r ∧ L σ τ r = u}
  let e : EuclideanSpace ℝ (Fin 3) → W := fun u =>
    if hu : ∃ σ τ r, 0 ≤ r ∧ L σ τ r = u then
      srShift T hW ep em hu.choose (ztHP T hW c d x hu.choose_spec.choose hu.choose_spec.choose_spec.choose)
    else T.vertex
  have hLdist : ∀ σ τ r σ' τ' r', 0 ≤ r → 0 ≤ r' →
      dist (srShift T hW ep em σ (ztHP T hW c d x τ r))
        (srShift T hW ep em σ' (ztHP T hW c d x τ' r')) = dist (L σ τ r) (L σ' τ' r') := by
    intro σ τ r σ' τ' r' hr hr'
    have hsq : dist (srShift T hW ep em σ (ztHP T hW c d x τ r))
        (srShift T hW ep em σ' (ztHP T hW c d x τ' r')) ^ 2 = dist (L σ τ r) (L σ' τ' r') ^ 2 := by
      rw [hdist_all σ τ r σ' τ' r' hr hr', dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, L, srChartL, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hz2 := ztL_norm_sq hnc' hnx' hcs' (τ - τ') (r - r')
      rw [← ztL_sub, Complex.sq_norm, Complex.normSq_apply] at hz2
      simp only [Complex.sub_re, Complex.sub_im] at hz2
      linarith
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
  have he_eq : ∀ σ τ r, 0 ≤ r → e (L σ τ r) = srShift T hW ep em σ (ztHP T hW c d x τ r) := by
    intro σ τ r hr
    have hu : ∃ σ' τ' r', 0 ≤ r' ∧ L σ' τ' r' = L σ τ r := ⟨σ, τ, r, hr, rfl⟩
    have hev : e (L σ τ r) = srShift T hW ep em hu.choose
        (ztHP T hW c d x hu.choose_spec.choose hu.choose_spec.choose_spec.choose) := by
      simp only [e, dite_cond_eq_true (eq_true hu)]
    rw [hev]
    apply dist_eq_zero.mp
    rw [hLdist _ _ _ _ _ _ hu.choose_spec.choose_spec.choose_spec.1 hr,
      hu.choose_spec.choose_spec.choose_spec.2, dist_self]
  refine ⟨C, e, ?_, ?_, fun σ τ r hr => ⟨⟨σ, τ, r, hr, rfl⟩, he_eq σ τ r hr, by simp [L, srChartL], by
    ext i; fin_cases i <;> simp [L, srChartL] <;> ring⟩⟩
  · rintro u ⟨σ, τ, r, hr, rfl⟩ v ⟨σ', τ', r', hr', rfl⟩ a b ha hb _
    refine ⟨a * σ + b * σ', a * τ + b * τ', a * r + b * r', by positivity, ?_⟩
    have hc := ztL_comb nc' pxc' nx' τ r τ' r' a b
    ext i; fin_cases i <;> simp [L, srChartL]
    · ring
    · have := congrArg Complex.re hc; simp at this; linarith
    · have := congrArg Complex.im hc; simp at this; linarith
  · rintro u ⟨σ, τ, r, hr, rfl⟩ v ⟨σ', τ', r', hr', rfl⟩
    rw [he_eq σ τ r hr, he_eq σ' τ' r' hr', hLdist _ _ _ _ _ _ hr hr']

/-- `srShift σ` is an isometry of `Parallel up um` that commutes with segments and preserves
`dist (log P x) (log P y)`. -/
theorem sr_shift_segment {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hx : T.Parallel up um x) (hy : T.Parallel up um y) (σ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    srShift T hW up um σ (CATZero.segment hW x y t) =
      CATZero.segment hW (srShift T hW up um σ x) (srShift T hW up um σ y) t := by
  have hdiso : ∀ {a b : W}, T.Parallel up um a → T.Parallel up um b →
      dist (srShift T hW up um σ a) (srShift T hW up um σ b) = dist a b := fun {a b} ha hb => by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 ha hb σ σ
    have hsq : dist (srShift T hW up um σ a) (srShift T hW up um σ b) ^ 2 = dist a b ^ 2 := by linarith
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
  have hseg : T.Parallel up um (CATZero.segment hW x y t) := (sr_parallel_segment (hW := hW) hop hx hy ht).1
  exact CATZero.eq_segment_of_dist hW ht
    (by rw [hdiso hx hseg, hdiso hx hy]; exact CATZero.segment_left hW x y ht)
    (by rw [hdiso hseg hy, hdiso hx hy]; exact CATZero.segment_right hW x y ht)

theorem sr_dist_log_shift {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um p x y : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hp : T.Parallel up um p) (hx : T.Parallel up um x) (hy : T.Parallel up um y) (σ : ℝ) :
    dist (TangentCone.log hW (srShift T hW up um σ p) (srShift T hW up um σ x))
         (TangentCone.log hW (srShift T hW up um σ p) (srShift T hW up um σ y)) =
      dist (TangentCone.log hW p x) (TangentCone.log hW p y) := by
  have h1 := TangentCone.approxDist_tendsto hW p (TangentRay.log hW p x) (TangentRay.log hW p y)
  have h2 := TangentCone.approxDist_tendsto hW (srShift T hW up um σ p)
    (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ x))
    (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ y))
  have hev : ∀ᶠ n : ℕ in atTop,
      TangentCone.approxDist hW (srShift T hW up um σ p)
        (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ x))
        (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ y)) n =
      TangentCone.approxDist hW p (TangentRay.log hW p x) (TangentRay.log hW p y) n := by
    filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).eventually (ge_mem_nhds zero_lt_one)] with n hn
    simp only [TangentCone.approxDist, TangentCone.atScale, TangentRay.log, NNReal.coe_one, mul_one]
    have ht : TangentCone.shrink n ∈ Icc (0 : ℝ) 1 := ⟨(TangentCone.shrink_pos n).le, hn⟩
    rw [← sr_shift_segment hop hu1 hp hx σ ht, ← sr_shift_segment hop hu1 hp hy σ ht]
    have hsx := (sr_parallel_segment (hW := hW) hop hp hx ht).1
    have hsy := (sr_parallel_segment (hW := hW) hop hp hy ht).1
    have hsq : dist (srShift T hW up um σ (CATZero.segment hW p x (TangentCone.shrink n)))
        (srShift T hW up um σ (CATZero.segment hW p y (TangentCone.shrink n))) ^ 2 =
        dist (CATZero.segment hW p x (TangentCone.shrink n))
        (CATZero.segment hW p y (TangentCone.shrink n)) ^ 2 := by
      have h := sr_shift_dist_sq (hW := hW) hop hu1 hsx hsy σ σ; linarith
    rw [(pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq]
  have h2' := h2.congr' hev
  have hlim := tendsto_nhds_unique h2' h1
  change dist (UniformSpace.Completion.coe' _) (UniformSpace.Completion.coe' _) =
    dist (UniformSpace.Completion.coe' _) (UniformSpace.Completion.coe' _)
  rw [UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact hlim

set_option maxHeartbeats 1200000 in
/-- Lower bound on `H.diagonal (insert (shift (σ + δ) (w 1)) (shift σ '' {w 0, w 1, w 2}))`
at a differentiability contact `P = [w i, w j](l)`, in terms of `meanWidth` in `ℝ³`. -/

theorem sr_cat0_barycenter {Y : Type} [MetricSpace Y] [CompleteSpace Y] (hY : CATZero Y)
    {k : ℕ} (hk : 0 < k) (x : Fin k → Y) (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) :
    ∃! p : Y, ∀ y : Y, ∑ i, m i * dist p (x i) ^ 2 ≤ ∑ i, m i * dist y (x i) ^ 2 := by
  haveI : Nonempty Y := ⟨x ⟨0, hk⟩⟩
  set W := ∑ i, m i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hm i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let F : Y → ℝ := fun z => (∑ i, m i * dist z (x i) ^ 2) / W
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hb : BddBelow (Set.range F) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) hW.le⟩
  have hc : ∀ a b, F (CATZero.mid hY a b) ≤ (F a + F b) / 2 - dist a b ^ 2 / 4 := by
    intro a b
    dsimp only [F]
    rw [div_le_iff₀ hW]
    have hsum : ∑ i, m i * dist (CATZero.mid hY a b) (x i) ^ 2 ≤
        (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 - W * dist a b ^ 2 / 4 := by
      have hterm : ∀ i, m i * dist (CATZero.mid hY a b) (x i) ^ 2 ≤
          (m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4 := fun i => by
        have hcn := CATZero.mid_cn hY a b (x i)
        rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at hcn
        nlinarith [hm i]
      calc _ ≤ ∑ i, ((m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
              ← Finset.sum_mul]
    have hmul : ((∑ i, m i * dist a (x i) ^ 2) / W + (∑ i, m i * dist b (x i) ^ 2) / W) / 2 * W =
        (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 := by field_simp [hW.ne']
    rw [sub_mul, hmul]; linarith
  obtain ⟨p, hp⟩ := HyperbolicObstruction.strongly_convex_minimum (CATZero.mid hY) F hF hb hc
  have hv := HyperbolicObstruction.strongly_convex_variance (CATZero.mid hY)
    (fun a b => CATZero.dist_left_mid hY a b) F hc p hp
  have hpF : ∀ y, ∑ i, m i * dist p (x i) ^ 2 ≤ ∑ i, m i * dist y (x i) ^ 2 := fun y =>
    (div_le_div_iff_of_pos_right hW).1 (hp y)
  refine ⟨p, hpF, fun q hq => ?_⟩
  have h1 := hv q
  have h2 : F q ≤ F p := div_le_div_of_nonneg_right (hq p) hW.le
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := p) (y := q)])).symm

/-- Differentiability points of `ν ↦ dist vk ([vi, vj](ν))²` accumulate at every interior `l ∈ (0,1)`. -/
theorem sr_diff_seq {Y : Type} [MetricSpace Y] (hY : CATZero Y) (vi vj vk : Y)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ (μ f' : ℕ → ℝ),
      (∀ n, 0 < μ n ∧ μ n < 1) ∧
      Tendsto μ atTop (𝓝 l) ∧
      ∀ n, HasDerivAt (fun ν => dist vk (CATZero.segment hY vi vj ν) ^ 2) (f' n) (μ n) := by
  set seg := CATZero.segment hY vi vj
  set D := dist vi vj
  have hsd : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) 1, dist (seg μ) (seg ν) = |μ - ν| * D :=
    (CATZero.segment_spec hY vi vj).2.2
  let pr : ℝ → ℝ := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ : ℝ)
  have hpr : ∀ μ, pr μ ∈ Icc (0 : ℝ) 1 := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ).2
  set R := dist vk vi + D
  let g : ℝ → ℝ := fun μ => dist vk (seg (pr μ)) ^ 2
  have hbd : ∀ μ, dist vk (seg (pr μ)) ≤ R := fun μ => by
    have h0 := hsd (pr μ) (hpr μ) 0 ⟨le_rfl, zero_le_one⟩
    have h00 : seg 0 = vi := (CATZero.segment_spec hY vi vj).1
    rw [h00] at h0
    have ht := dist_triangle vk vi (seg (pr μ))
    have : |pr μ - 0| * D ≤ D := by
      rw [sub_zero, abs_of_nonneg (hpr μ).1]
      exact mul_le_of_le_one_left dist_nonneg (hpr μ).2
    rw [dist_comm vi] at ht; simp only [R]; linarith
  have hlip : LipschitzWith (2 * R * D).toNNReal g := by
    apply LipschitzWith.of_dist_le'
    intro μ ν
    have hd := hsd (pr μ) (hpr μ) (pr ν) (hpr ν)
    have hp' := Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) (c := μ) (d := ν) zero_le_one
    have htri := abs_dist_sub_le (seg (pr μ)) (seg (pr ν)) vk
    rw [dist_comm (seg (pr μ)) vk, dist_comm (seg (pr ν)) vk, hd] at htri
    rw [Real.dist_eq, Real.dist_eq]; simp only [g]
    have hb1 := hbd μ; have hb2 := hbd ν; have hD := dist_nonneg (x := vi) (y := vj)
    rw [sq_sub_sq, abs_mul]
    have hsum : |dist vk (seg (pr μ)) + dist vk (seg (pr ν))| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hdiff : |dist vk (seg (pr μ)) - dist vk (seg (pr ν))| ≤ D * |μ - ν| := by
      calc _ ≤ |pr μ - pr ν| * D := htri
        _ ≤ |μ - ν| * D := mul_le_mul_of_nonneg_right hp' hD
        _ = D * |μ - ν| := mul_comm _ _
    calc _ ≤ (2 * R) * (D * |μ - ν|) := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = 2 * R * D * |μ - ν| := by ring
  have hae := hlip.ae_differentiableAt (μ := (volume : Measure ℝ))
  have hpt : ∀ n : ℕ, ∃ μ, 0 < μ ∧ μ < 1 ∧ |μ - l| < 1 / ((n : ℝ) + 1) ∧ DifferentiableAt ℝ g μ := by
    intro n
    set δ := min (1 / ((n : ℝ) + 1)) (min l (1 - l))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min hl0 (by linarith))
    have hvol : (volume : Measure ℝ) (Ioo (l - δ) (l + δ)) ≠ 0 := by
      rw [Real.volume_Ioo]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    obtain ⟨μ, hμ, hdμ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae hae)
    have h1 : δ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
    have h2 : δ ≤ l := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ ≤ 1 - l := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨μ, by linarith [hμ.1], by linarith [hμ.2], ?_, hdμ⟩
    rw [abs_lt]; constructor <;> linarith [hμ.1, hμ.2]
  choose μ hμ0 hμ1 hμl hμd using hpt
  refine ⟨μ, fun n => deriv g (μ n), fun n => ⟨hμ0 n, hμ1 n⟩, ?_, fun n => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith [hμl n]
  · apply (hμd n).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (hμ0 n) (hμ1 n)] with ν hν
    simp only [g, pr, Set.projIcc_of_mem zero_le_one ⟨hν.1.le, hν.2.le⟩]

/-- Positivity and upper-side identities for `(s, e, t)` on the open simplex `(z₀, z₁, z₂) > 0`. -/
theorem sr_simplex_facts (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    let s : Fin 3 → ℝ := ![fs z₀ z₁ z₂ z₀, fs z₀ z₁ z₂ z₁, fs z₀ z₁ z₂ z₂]
    let e : ℝ := s 0 + s 1 + s 2 - 2
    let t : Fin 3 → ℝ := fun k => 2 * s k - e
    0 < e ∧ (∀ k, 0 < s k ∧ s k < 1 ∧ 0 < t k) := by
  intro s e t
  have hΔ : 0 < fDelta z₀ z₁ z₂ := zb_fDelta_pos z₀ z₁ z₂ hz₀ hz₁ hz₂
  have he_eq : e = 2 * z₀ * z₁ * z₂ / fDelta z₀ z₁ z₂ := by
    simp only [e, s, fs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← add_div, ← add_div, eq_div_iff hΔ.ne', sub_mul, div_mul_cancel₀ _ hΔ.ne']
    unfold fS fDelta fZ; ring
  have hs0_pos : 0 < s 0 := by
    simp only [s, fs, Matrix.cons_val_zero]
    refine div_pos ?_ hΔ; unfold fS fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
  have hs1_pos : 0 < s 1 := by
    simp only [s, fs, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine div_pos ?_ hΔ; unfold fS fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
  have hs2_pos : 0 < s 2 := by
    simp only [s, fs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine div_pos ?_ hΔ; unfold fS fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
  have hs0_lt : s 0 < 1 := by
    simp only [s, fs, Matrix.cons_val_zero]
    rw [div_lt_one hΔ]
    have hdiff : fDelta z₀ z₁ z₂ - fS z₀ z₁ z₂ z₀ = (z₁ + z₂) * (z₁ * z₂) := by unfold fDelta fS fZ; ring
    have : 0 < (z₁ + z₂) * (z₁ * z₂) := by positivity
    linarith
  have hs1_lt : s 1 < 1 := by
    simp only [s, fs, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_one hΔ]
    have hdiff : fDelta z₀ z₁ z₂ - fS z₀ z₁ z₂ z₁ = (z₀ + z₂) * (z₀ * z₂) := by unfold fDelta fS fZ; ring
    have : 0 < (z₀ + z₂) * (z₀ * z₂) := by positivity
    linarith
  have hs2_lt : s 2 < 1 := by
    simp only [s, fs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [div_lt_one hΔ]
    have hdiff : fDelta z₀ z₁ z₂ - fS z₀ z₁ z₂ z₂ = (z₀ + z₁) * (z₀ * z₁) := by unfold fDelta fS fZ; ring
    have : 0 < (z₀ + z₁) * (z₀ * z₁) := by positivity
    linarith
  have ht_pos : ∀ k : Fin 3, 0 < t k := fun k => by
    have hR0 : 0 < fR z₀ z₁ z₂ z₁ z₂ := by unfold fR fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
    have hR1 : 0 < fR z₀ z₁ z₂ z₂ z₀ := by unfold fR fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
    have hR2 : 0 < fR z₀ z₁ z₂ z₀ z₁ := by unfold fR fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
    fin_cases k <;> simp only [t, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · have : 2 * s 0 - e = 2 * z₀ * fR z₀ z₁ z₂ z₁ z₂ / fDelta z₀ z₁ z₂ := by
        rw [he_eq]; simp only [s, fs, Matrix.cons_val_zero]
        rw [mul_div_assoc', ← sub_div]; congr 1; unfold fS fR fZ; ring
      rw [this]; positivity
    · have : 2 * s 1 - e = 2 * z₁ * fR z₀ z₁ z₂ z₂ z₀ / fDelta z₀ z₁ z₂ := by
        rw [he_eq]; simp only [s, fs, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_div_assoc', ← sub_div]; congr 1; unfold fS fR fZ; ring
      rw [this]; positivity
    · have : 2 * s 2 - e = 2 * z₂ * fR z₀ z₁ z₂ z₀ z₁ / fDelta z₀ z₁ z₂ := by
        rw [he_eq]; simp only [s, fs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [mul_div_assoc', ← sub_div]; congr 1; unfold fS fR fZ; ring
      rw [this]; positivity
  refine ⟨by rw [he_eq]; positivity, fun k => ?_⟩
  fin_cases k
  · exact ⟨hs0_pos, hs0_lt, ht_pos 0⟩
  · exact ⟨hs1_pos, hs1_lt, ht_pos 1⟩
  · exact ⟨hs2_pos, hs2_lt, ht_pos 2⟩

/-- From a chord-triangle bound at the `wj/(wi+wj)`-point of `[w i, w j]` in `T_p Y` (where `p`
is the `m`-barycenter of `v`), deduce the (B.1) inequality via `zb_sector` and `zb_B1_alg`. -/
theorem sr_B1_from_chord
    {Y : Type} [MetricSpace Y] (hY : CATZero Y) (v : Fin 3 → Y)
    (p : Y) (m : Fin 3 → ℝ) (hm0 : ∀ a, 0 < m a)
    (hmin : ∀ y : Y, ∑ a, m a * dist p (v a) ^ 2 ≤ ∑ a, m a * dist y (v a) ^ 2)
    {k i j : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    {wi wj p0 q0 : ℝ} (hwi : 0 < wi) (hwj : 0 < wj)
    (hineq :
      let w : Fin 3 → TangentCone hY p := fun a => TangentCone.log hY p (v a)
      let P := CATZero.segment (TangentCone.catZero hY p) (w i) (w j) (wj / (wi + wj))
      (1 - wj / (wi + wj)) * dist P (w i) ^ 2 + (wj / (wi + wj)) * dist P (w j) ^ 2 +
        dist P (w k) ^ 2 ≤ (1 - wj / (wi + wj)) * p0 ^ 2 + (wj / (wi + wj)) * q0 ^ 2) :
    let r : Fin 3 → ℝ := fun a => dist p (v a)
    let d : Fin 3 → ℝ := ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))]
    let D := zbD m r d
    wi * (d j ^ 2 - 2 * D i / m k) + wj * (d i ^ 2 - 2 * D j / m k) ≤ wi * p0 ^ 2 + wj * q0 ^ 2 := by
  intro r d D
  have hY2 := TangentCone.catZero hY p
  set T2 := TangentCone.coneData hY p
  set w : Fin 3 → TangentCone hY p := fun a => TangentCone.log hY p (v a)
  have hk_eq : zbThird i j = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [zbThird]
  have hW : 0 < wi + wj := by linarith
  set l := wj / (wi + wj)
  have hl0 : 0 < l := div_pos hwj hW
  have hl1 : l < 1 := (div_lt_one hW).mpr (by linarith)
  set P := CATZero.segment hY2 (w i) (w j) l
  have hpair_G : ∀ a b : Fin 3, T2.pairing (w a) (w b) = zbG r d a b := fun a b => by
    by_cases hab : a = b
    · subst hab; rw [T2.pairing_self, TangentCone.normSq_log, zbG_self]
    · rw [zbG_ne r d hab]; unfold ConeData.pairing
      rw [TangentCone.normSq_log, TangentCone.normSq_log]
      have hd_eq : dist (w a) (w b) = d (zbThird a b) := by
        fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
          simp only [d, zbThird, w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
      rw [hd_eq]
  obtain ⟨hs1, hs2, hs3⟩ := zb_sector T2 hY2 (w i) (w j) l hl0.le hl1.le
  rw [TangentCone.normSq_log, hpair_G i j] at hs1
  rw [TangentCone.normSq_log, hpair_G i j] at hs2
  rw [TangentCone.normSq_log, TangentCone.normSq_log, hpair_G i j] at hs3
  have e1 : (wi + wj) * (1 - l) = wi := by simp only [l]; field_simp [hW.ne']; ring
  have e2 : (wi + wj) * l = wj := by simp only [l]; field_simp [hW.ne']
  have h1 : (wi + wj) * T2.pairing P (w i) = wi * r i ^ 2 + wj * zbG r d i j := by
    rw [hs1]; linear_combination e1 * r i ^ 2 + e2 * zbG r d i j
  have h2 : (wi + wj) * T2.pairing P (w j) = wi * zbG r d i j + wj * r j ^ 2 := by
    rw [hs2]; linear_combination e1 * zbG r d i j + e2 * r j ^ 2
  have h3 : (wi + wj) ^ 2 * T2.normSq P =
      wi ^ 2 * r i ^ 2 + 2 * wi * wj * zbG r d i j + wj ^ 2 * r j ^ 2 := by
    rw [hs3]
    calc (wi + wj) ^ 2 * ((1 - l) ^ 2 * r i ^ 2 + 2 * l * (1 - l) * zbG r d i j + l ^ 2 * r j ^ 2)
        = ((wi + wj) * (1 - l)) ^ 2 * r i ^ 2 + 2 * ((wi + wj) * (1 - l)) * ((wi + wj) * l) * zbG r d i j +
            ((wi + wj) * l) ^ 2 * r j ^ 2 := by ring
      _ = wi ^ 2 * r i ^ 2 + 2 * wi * wj * zbG r d i j + wj ^ 2 * r j ^ 2 := by rw [e1, e2]
  have hc : wi * (T2.normSq P + r i ^ 2 - 2 * T2.pairing P (w i)) +
      wj * (T2.normSq P + r j ^ 2 - 2 * T2.pairing P (w j)) +
      (wi + wj) * (T2.normSq P + r k ^ 2 - 2 * T2.pairing P (w k)) ≤ wi * p0 ^ 2 + wj * q0 ^ 2 := by
    have hdP : ∀ a : Fin 3, dist P (w a) ^ 2 = T2.normSq P + r a ^ 2 - 2 * T2.pairing P (w a) := fun a => by
      rw [T2.dist_sq, TangentCone.normSq_log]
    rw [← hdP i, ← hdP j, ← hdP k]
    have hmul := mul_le_mul_of_nonneg_left hineq hW.le
    calc wi * dist P (w i) ^ 2 + wj * dist P (w j) ^ 2 + (wi + wj) * dist P (w k) ^ 2
        = ((wi + wj) * (1 - l)) * dist P (w i) ^ 2 + ((wi + wj) * l) * dist P (w j) ^ 2 +
            (wi + wj) * dist P (w k) ^ 2 := by rw [e1, e2]
      _ = (wi + wj) * ((1 - l) * dist P (w i) ^ 2 + l * dist P (w j) ^ 2 + dist P (w k) ^ 2) := by ring
      _ ≤ (wi + wj) * ((1 - l) * p0 ^ 2 + l * q0 ^ 2) := hmul
      _ = ((wi + wj) * (1 - l)) * p0 ^ 2 + ((wi + wj) * l) * q0 ^ 2 := by ring
      _ = wi * p0 ^ 2 + wj * q0 ^ 2 := by rw [e1, e2]
  have hfv := zb_wpairing_cone hY p v m (fun a => (hm0 a).le) hmin P
  rw [zb_sum_three i j hij, hk_eq] at hfv
  have halg := zb_B1_alg wi wj (m i) (m j) (m k) (r i) (r j) (r k) (d i) (d j) (zbG r d i j)
    (T2.pairing P (w i)) (T2.pairing P (w j)) (T2.pairing P (w k)) (T2.normSq P) p0 q0
    hwi hwj (hm0 k) h1 h2 h3 hc hfv
  have hDi : D i = -(m i * r i ^ 2 + m j * zbG r d i j + m k * ((r i ^ 2 + r k ^ 2 - d j ^ 2) / 2)) := by
    simp only [D, zbD, zb_sum_three i j hij, hk_eq, zbG_self, zbG_ne r d hki.symm,
      zbThird_left i j hij]
    rw [show zbThird i k = j by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [zbThird]]
    ring
  have hDj : D j = -(m i * zbG r d i j + m j * r j ^ 2 + m k * ((r j ^ 2 + r k ^ 2 - d i ^ 2) / 2)) := by
    simp only [D, zbD, zb_sum_three i j hij, hk_eq, zbG_self, zbG_comm r d j i, zbG_ne r d hkj.symm]
    rw [show zbThird j k = i by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [zbThird]]
    ring
  rw [hDi, hDj]; exact halg

end ParallelChart

end Modular
end APSPResearch
