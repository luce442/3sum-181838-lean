/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactHemi of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGauss2
import Submission.Egret.ModSrContactChart
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — Geometric Hemisphere Pair Bound (ModSrContactHemi)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace

section HemispherePairBound

set_option maxHeartbeats 1200000 in
theorem sr_contact_shifted_meanWidth
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    {z : ℝ} (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l) :
    ∃ p0 p1 p2 : EuclideanSpace ℝ (Fin 3),
      p0 0 = -z / 2 ∧ p1 = 0 ∧ p2 0 = z / 2 ∧
      dist p1 p2 = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1))
                        (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      dist p0 p2 = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                        (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      dist p0 p1 = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                        (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1)) ∧
      ∀ σ δ : ℝ,
        meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
            (Finset.insert_nonempty _ _) ≤
          H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
            srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)} := by
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have h1l : 0 ≤ 1 - l := by linarith
  set P := CATZero.segment hW (w i) (w j) l
  have hPpar : T.Parallel up um P := (sr_parallel_segment (hW := hW) hop (hw i) (hw j) hl).1
  -- Build a fixed Euclidean triangle `{p0, p1, p2}` from `sr_chart3D` at `P` (independent of `σ, δ`).
  have hub0 := zt_parallel_bound hW (w i) (w j) (w k) hl0 hl1 hf
  have hWp0 := TangentCone.catZero hW P
  set Tp0 := TangentCone.coneData hW P
  have hls0 : ∀ {x : W}, T.Parallel up um x → _ := fun hx => sr_log_shift (hW := hW) hop hu1 hPpar hx
  set ep0 := TangentCone.log hW P (srShift T hW up um 1 P)
  set em0 := TangentCone.log hW P (srShift T hW up um (-1) P)
  have hopE0 : Tp0.Opposite ep0 em0 := (hls0 (hw 0)).1
  have he10 : Tp0.normSq ep0 = 1 := (hls0 (hw 0)).2.1
  set li0 := TangentCone.log hW P (w i)
  set lj0 := TangentCone.log hW P (w j)
  set lk0 := TangentCone.log hW P (w k)
  set c0 := Tp0.scale (1 - l) li0
  set d0 := Tp0.scale l lj0
  have hopC0 : Tp0.Opposite c0 d0 := by
    have hPi : dist P (w i) = l * dist (w i) (w j) := by rw [dist_comm]; exact CATZero.segment_left hW (w i) (w j) hl
    have hPj : dist P (w j) = (1 - l) * dist (w i) (w j) := CATZero.segment_right hW (w i) (w j) hl
    have hij_d : dist li0 lj0 = dist (w i) (w j) := by
      have e := TangentCone.log_dist_on_segment hW (w i) (w j) (v := l) (s := 0) (u := 1) hl
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      rw [(CATZero.segment_spec hW (w i) (w j)).1, (CATZero.segment_spec hW (w i) (w j)).2.1] at e; exact e
    have hni : Tp0.normSq li0 = (l * dist (w i) (w j)) ^ 2 := by rw [TangentCone.normSq_log, hPi]
    have hnj : Tp0.normSq lj0 = ((1 - l) * dist (w i) (w j)) ^ 2 := by rw [TangentCone.normSq_log, hPj]
    have hpij : Tp0.pairing li0 lj0 = -(l * (1 - l) * dist (w i) (w j) ^ 2) := by
      unfold ConeData.pairing; rw [hni, hnj, hij_d]; ring
    exact ⟨by rw [Tp0.normSq_scale h1l, Tp0.normSq_scale hl0.le, hni, hnj]; ring,
           by rw [Tp0.pairing_scale h1l hl0.le, hpij, Tp0.normSq_scale h1l, hni]; ring⟩
  have hparC0 : Tp0.Parallel c0 d0 lk0 := by
    have hPi : dist P (w i) = l * dist (w i) (w j) := by rw [dist_comm]; exact CATZero.segment_left hW (w i) (w j) hl
    have hPj : dist P (w j) = (1 - l) * dist (w i) (w j) := CATZero.segment_right hW (w i) (w j) hl
    have hlo := Tp0.opposite_pairing hWp0 hopC0 lk0
    rw [Tp0.pairing_scale_left h1l, Tp0.pairing_scale_left hl0.le] at hlo
    unfold ConeData.Parallel
    rw [Tp0.pairing_scale_left h1l, Tp0.pairing_scale_left hl0.le]
    unfold ConeData.pairing at hlo ⊢
    rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, hPi, hPj] at hlo ⊢
    nlinarith
  obtain ⟨C0, e0, _, he0, hL0⟩ := sr_chart3D (T := Tp0) (hW := hWp0) hopE0 he10 hopC0 hparC0
    (Tp0.parallel_scale (hls0 (hw i)).2.2.1 h1l) (Tp0.parallel_scale (hls0 (hw j)).2.2.1 hl0.le)
    (hls0 (hw k)).2.2.1
  let L0 := srChartL (Tp0.pairing ep0 c0) (Tp0.pairing ep0 lk0)
    (Tp0.normSq c0 - Tp0.pairing ep0 c0 ^ 2)
    (Tp0.pairing c0 lk0 - Tp0.pairing ep0 c0 * Tp0.pairing ep0 lk0)
    (Tp0.normSq lk0 - Tp0.pairing ep0 lk0 ^ 2)
  -- Parameter `(τ_a, r_a)` representing `log P (w a)` in the half-plane `(c0, d0, lk0)`.
  let τp : Fin 3 → ℝ := fun a => if a = i then 1 / (1 - l) else if a = j then -(1 / l) else 0
  let rp : Fin 3 → ℝ := fun a => if a = i then 0 else if a = j then 0 else 1
  have hrp : ∀ a, 0 ≤ rp a := fun a => by dsimp [rp]; split_ifs <;> norm_num
  have hHP_eq : ∀ {W' : Type} [MetricSpace W'] {T' : ConeData W'} {hW' : CATZero W'}
      {ui uj uk : W'} (h1 : T'.scale (1 / (1 - l)) (T'.scale (1 - l) ui) = ui)
      (h2 : T'.scale (1 / l) (T'.scale l uj) = uj) (a : Fin 3),
      ztHP T' hW' (T'.scale (1 - l) ui) (T'.scale l uj) uk (τp a) (rp a) =
        if a = i then ui else if a = j then uj else uk := by
    intro W' _ T' hW' ui uj uk h1 h2 a
    dsimp [τp, rp, ztHP, ConeData.translate]
    have hve : ∀ y : W', T'.add hW' T'.vertex y = y := fun y => by
      have hp0 : T'.pairing T'.vertex y = 0 := by
        unfold ConeData.pairing ConeData.normSq; simp [dist_self]
      have hn0 : T'.normSq T'.vertex = 0 := by unfold ConeData.normSq; simp [dist_self]
      have hns := T'.normSq_add hW' T'.vertex y
      rw [hn0, hp0] at hns
      have hpa := T'.pairing_add hW' y T'.vertex y
      rw [T'.pairing_comm y T'.vertex, hp0, T'.pairing_self] at hpa
      have hd : dist y (T'.add hW' T'.vertex y) ^ 2 ≤ 0 := by rw [T'.dist_sq]; linarith
      exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := y) (y := T'.add hW' T'.vertex y)])).symm
    by_cases hai : a = i
    · rw [ite_eq_left_iff.mpr (fun h => absurd hai h), ite_eq_left_iff.mpr (fun h => absurd hai h),
        ite_eq_left_iff.mpr (fun h => absurd hai h),
        ite_eq_left_iff.mpr (fun h => absurd (by positivity : 0 ≤ 1 / (1 - l)) h),
        T'.scale_zero, h1, hve]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hai), ite_eq_right_iff.mpr (fun h => absurd h hai),
        ite_eq_right_iff.mpr (fun h => absurd h hai)]
      by_cases haj : a = j
      · rw [ite_eq_left_iff.mpr (fun h => absurd haj h), ite_eq_left_iff.mpr (fun h => absurd haj h),
          ite_eq_left_iff.mpr (fun h => absurd haj h),
          ite_eq_right_iff.mpr (fun h => absurd h (by linarith [show (0 : ℝ) < 1 / l by positivity])),
          neg_neg, T'.scale_zero, h2, hve]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h haj), ite_eq_right_iff.mpr (fun h => absurd h haj),
          ite_eq_right_iff.mpr (fun h => absurd h haj),
          ite_eq_left_iff.mpr (fun h => absurd le_rfl h), T'.scale_zero, T'.scale_one, T'.add_vertex]
  have hfin3 : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := fun a => by
    by_cases h1 : a = i
    · exact Or.inl h1
    · by_cases h2 : a = j
      · exact Or.inr (Or.inl h2)
      · right; right; ext
        have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
        have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
        omega
  have hlog_eq : ∀ a : Fin 3, e0 (L0 0 (τp a) (rp a)) = TangentCone.log hW P (w a) := by
    intro a
    rw [(hL0 0 (τp a) (rp a) (hrp a)).2.1, sr_shift_zero]
    have h1 : Tp0.scale (1 / (1 - l)) c0 = li0 := by
      rw [Tp0.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by field_simp [show 1 - l ≠ 0 by linarith], Tp0.scale_one]
    have h2 : Tp0.scale (1 / l) d0 = lj0 := by
      rw [Tp0.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, Tp0.scale_one]
    rw [hHP_eq h1 h2 a]
    rcases hfin3 a with rfl | rfl | rfl
    · simp [li0]
    · simp [hij.symm, lj0]
    · simp [hik.symm, hjk.symm, lk0]
  set u0 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a => L0 0 (τp a) (rp a)
  set p0 := u0 0 - u0 1
  set p1 := u0 1 - u0 1
  set p2 := u0 2 - u0 1
  have hu0_coord : ∀ a : Fin 3, (u0 a) 0 = T.pairing up (w a) - T.pairing up P := by
    intro a
    have hpair := (hls0 (hw a)).2.2.2.1
    rw [← hlog_eq a] at hpair
    have hL := (hL0 0 (τp a) (rp a) (hrp a))
    have hpar_eq : Tp0.pairing ep0 (ztHP Tp0 hWp0 c0 d0 lk0 (τp a) (rp a)) =
        τp a * Tp0.pairing ep0 c0 + rp a * Tp0.pairing ep0 lk0 := by
      have h1s : Tp0.scale (1 / (1 - l)) c0 = li0 := by
        rw [Tp0.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by field_simp [show 1 - l ≠ 0 by linarith], Tp0.scale_one]
      have h2s : Tp0.scale (1 / l) d0 = lj0 := by
        rw [Tp0.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, Tp0.scale_one]
      have hdp : Tp0.pairing ep0 d0 = -Tp0.pairing ep0 c0 := by
        have h0 := sr_parallel_add (hW := hWp0) hopE0 (Tp0.parallel_scale (hls0 (hw i)).2.2.1 h1l)
          (Tp0.parallel_scale (hls0 (hw j)).2.2.1 hl0.le)
        have hcd0 : Tp0.add hWp0 c0 d0 = Tp0.vertex := by
          apply dist_eq_zero.mp; rw [dist_comm]
          have hns := Tp0.normSq_add hWp0 c0 d0
          rw [hopC0.2, ← hopC0.1] at hns; unfold ConeData.normSq at hns
          nlinarith [dist_nonneg (x := Tp0.vertex) (y := Tp0.add hWp0 c0 d0)]
        have hpv : Tp0.pairing ep0 Tp0.vertex = 0 := by
          unfold ConeData.pairing ConeData.normSq; simp [dist_self, dist_comm]
        rw [hcd0, hpv] at h0; linarith
      rw [hHP_eq h1s h2s a]
      rcases hfin3 a with rfl | rfl | rfl
      · simp only [↓reduceIte, τp, rp, zero_mul, add_zero, c0, Tp0.pairing_scale_right h1l]
        field_simp [show 1 - l ≠ 0 by linarith]
      · simp only [hij.symm, ↓reduceIte, τp, rp, zero_mul, add_zero, d0]
        rw [Tp0.pairing_scale_right hl0.le] at hdp
        have : -(1 / l) * Tp0.pairing ep0 c0 = Tp0.pairing ep0 lj0 := by
          rw [show Tp0.pairing ep0 c0 = -(l * Tp0.pairing ep0 lj0) by linarith]; field_simp
        exact this.symm
      · simp only [hik.symm, hjk.symm, ↓reduceIte, τp, rp, zero_mul, one_mul, zero_add]
    rw [hL.2.2.1, zero_add, ← hpar_eq, ← sr_shift_zero Tp0 hWp0 ep0 em0 (ztHP Tp0 hWp0 c0 d0 lk0 (τp a) (rp a)),
      ← hL.2.1, hpair]
  have hp0_0 : p0 0 = -z / 2 := by simp [p0, hu0_coord, hcoord.1]
  have hp1_0 : p1 = 0 := sub_self (u0 1)
  have hp2_0 : p2 0 = z / 2 := by simp [p2, hu0_coord, hcoord.2]
  have hdp : ∀ a b : Fin 3, dist (u0 a - u0 1) (u0 b - u0 1) =
      dist (TangentCone.log hW P (w a)) (TangentCone.log hW P (w b)) := fun a b => by
    rw [dist_sub_right, ← he0 (u0 a) (hL0 0 (τp a) (rp a) (hrp a)).1
      (u0 b) (hL0 0 (τp b) (rp b) (hrp b)).1, hlog_eq a, hlog_eq b]
  refine ⟨p0, p1, p2, hp0_0, hp1_0, hp2_0, hdp 1 2, hdp 0 2, hdp 0 1, fun σ δ => ?_⟩
  -- For arbitrary `σ, δ`, work at `q := srShift σ P` and use `zt_logPrices` + `sr_chart3D` + `flatDiagonalLaw_chart`.
  set q := srShift T hW up um σ P
  set w' : Fin 3 → W := fun a => srShift T hW up um σ (w a)
  have hw' : ∀ a, T.Parallel up um (w' a) := fun a => (sr_parallel_shift (hW := hW) hop hu1 (hw a) σ).1
  have hqpar : T.Parallel up um q := (sr_parallel_shift (hW := hW) hop hu1 hPpar σ).1
  have hqseg : q = CATZero.segment hW (w' i) (w' j) l := sr_shift_segment hop hu1 (hw i) (hw j) σ hl
  have hf' : HasDerivAt (fun μ => dist (w' k) (CATZero.segment hW (w' i) (w' j) μ) ^ 2) f' l := by
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hl0 hl1] with μ hμ
    have hμ' : μ ∈ Icc (0 : ℝ) 1 := ⟨hμ.1.le, hμ.2.le⟩
    rw [← sr_shift_segment hop hu1 (hw i) (hw j) σ hμ']
    have hsp := (sr_parallel_segment (hW := hW) hop (hw i) (hw j) hμ').1
    have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw k) hsp σ σ
    linarith
  obtain ⟨Hq, hHq⟩ := zt_logPrices H hW q
  have hWq := TangentCone.catZero hW q
  set Tq := TangentCone.coneData hW q
  have hlsq : ∀ {x : W}, T.Parallel up um x → _ := fun hx => sr_log_shift (hW := hW) hop hu1 hqpar hx
  set ep := TangentCone.log hW q (srShift T hW up um 1 q)
  set em := TangentCone.log hW q (srShift T hW up um (-1) q)
  set li := TangentCone.log hW q (w' i)
  set lj := TangentCone.log hW q (w' j)
  set lk := TangentCone.log hW q (w' k)
  set c := Tq.scale (1 - l) li
  set d := Tq.scale l lj
  have hubq := zt_parallel_bound hW (w' i) (w' j) (w' k) hl0 hl1 hf'
  have hopC : Tq.Opposite c d := by
    have hqi : dist q (w' i) = l * dist (w' i) (w' j) := by
      rw [hqseg, dist_comm]; exact CATZero.segment_left hW (w' i) (w' j) hl
    have hqj : dist q (w' j) = (1 - l) * dist (w' i) (w' j) := by
      rw [hqseg]; exact CATZero.segment_right hW (w' i) (w' j) hl
    have hij_d : dist li lj = dist (w' i) (w' j) := by
      have e := TangentCone.log_dist_on_segment hW (w' i) (w' j) (v := l) (s := 0) (u := 1) hl
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      rw [(CATZero.segment_spec hW (w' i) (w' j)).1, (CATZero.segment_spec hW (w' i) (w' j)).2.1, ← hqseg] at e
      exact e
    have hni : Tq.normSq li = (l * dist (w' i) (w' j)) ^ 2 := by rw [TangentCone.normSq_log, hqi]
    have hnj : Tq.normSq lj = ((1 - l) * dist (w' i) (w' j)) ^ 2 := by rw [TangentCone.normSq_log, hqj]
    have hpij : Tq.pairing li lj = -(l * (1 - l) * dist (w' i) (w' j) ^ 2) := by
      unfold ConeData.pairing; rw [hni, hnj, hij_d]; ring
    exact ⟨by rw [Tq.normSq_scale h1l, Tq.normSq_scale hl0.le, hni, hnj]; ring,
           by rw [Tq.pairing_scale h1l hl0.le, hpij, Tq.normSq_scale h1l, hni]; ring⟩
  have hparC : Tq.Parallel c d lk := by
    have hqi : dist q (w' i) = l * dist (w' i) (w' j) := by
      rw [hqseg, dist_comm]; exact CATZero.segment_left hW (w' i) (w' j) hl
    have hqj : dist q (w' j) = (1 - l) * dist (w' i) (w' j) := by
      rw [hqseg]; exact CATZero.segment_right hW (w' i) (w' j) hl
    have hlo := Tq.opposite_pairing hWq hopC lk
    rw [Tq.pairing_scale_left h1l, Tq.pairing_scale_left hl0.le] at hlo
    unfold ConeData.Parallel
    rw [Tq.pairing_scale_left h1l, Tq.pairing_scale_left hl0.le]
    unfold ConeData.pairing at hlo ⊢
    rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, hqi, hqj] at hlo ⊢
    have hubq' : (1 - l) * dist li lk ^ 2 + l * dist lj lk ^ 2 ≤
        l * (1 - l) * dist (w' i) (w' j) ^ 2 + dist q (w' k) ^ 2 := by
      have hcast : ∀ (x y : W) (hxy : x = y),
          (1 - l) * dist (TangentCone.log hW x (w' i)) (TangentCone.log hW x (w' k)) ^ 2 +
            l * dist (TangentCone.log hW x (w' j)) (TangentCone.log hW x (w' k)) ^ 2 ≤
          l * (1 - l) * dist (w' i) (w' j) ^ 2 + dist x (w' k) ^ 2 →
          (1 - l) * dist (TangentCone.log hW y (w' i)) (TangentCone.log hW y (w' k)) ^ 2 +
            l * dist (TangentCone.log hW y (w' j)) (TangentCone.log hW y (w' k)) ^ 2 ≤
          l * (1 - l) * dist (w' i) (w' j) ^ 2 + dist y (w' k) ^ 2 := by
        rintro x _ rfl h; exact h
      exact hcast _ _ hqseg.symm hubq
    nlinarith
  obtain ⟨Cq, eq_, hCq, heq_, hLq⟩ := sr_chart3D (T := Tq) (hW := hWq)
    (hlsq (hw' 0)).1 (hlsq (hw' 0)).2.1 hopC hparC
    (Tq.parallel_scale (hlsq (hw' i)).2.2.1 h1l) (Tq.parallel_scale (hlsq (hw' j)).2.2.1 hl0.le)
    (hlsq (hw' k)).2.2.1
  let Lq := srChartL (Tq.pairing ep c) (Tq.pairing ep lk)
    (Tq.normSq c - Tq.pairing ep c ^ 2)
    (Tq.pairing c lk - Tq.pairing ep c * Tq.pairing ep lk)
    (Tq.normSq lk - Tq.pairing ep lk ^ 2)
  have hlog_eq_q : ∀ a : Fin 3, eq_ (Lq 0 (τp a) (rp a)) = TangentCone.log hW q (w' a) := by
    intro a
    rw [(hLq 0 (τp a) (rp a) (hrp a)).2.1, sr_shift_zero]
    have h1 : Tq.scale (1 / (1 - l)) c = li := by
      rw [Tq.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by field_simp [show 1 - l ≠ 0 by linarith], Tq.scale_one]
    have h2 : Tq.scale (1 / l) d = lj := by
      rw [Tq.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, Tq.scale_one]
    rw [hHP_eq h1 h2 a]
    rcases hfin3 a with rfl | rfl | rfl
    · simp [li]
    · simp [hij.symm, lj]
    · simp [hik.symm, hjk.symm, lk]
  have hlog_shift_q : eq_ (Lq δ (τp 1) (rp 1)) =
      TangentCone.log hW q (srShift T hW up um (σ + δ) (w 1)) := by
    rw [(hLq δ (τp 1) (rp 1) (hrp 1)).2.1]
    have h1 : ztHP Tq hWq c d lk (τp 1) (rp 1) = TangentCone.log hW q (w' 1) := by
      rw [← sr_shift_zero Tq hWq ep em (ztHP Tq hWq c d lk (τp 1) (rp 1)),
        ← (hLq 0 (τp 1) (rp 1) (hrp 1)).2.1, hlog_eq_q 1]
    rw [h1, ← (hlsq (hw' 1)).2.2.2.2 δ, sr_shift_add (hW := hW) hop hu1 (hw 1) δ σ, add_comm δ σ]
  set uq : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a => Lq 0 (τp a) (rp a)
  set vδ : EuclideanSpace ℝ (Fin 3) := Lq δ (τp 1) (rp 1)
  have hvδ : vδ = uq 1 + δ • EuclideanSpace.single 0 1 := (hLq δ (τp 1) (rp 1) (hrp 1)).2.2.2
  -- By `flatDiagonalLaw_chart`, `meanWidth {uq 0, uq 1, uq 2, vδ} = Hq.diagonal (log q '' S) ≤ H.diagonal S`.
  set S : Finset (EuclideanSpace ℝ (Fin 3)) := {uq 0, uq 1, uq 2, vδ}
  have hSC : (S : Set _) ⊆ Cq := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hLq 0 (τp 0) (rp 0) (hrp 0)).1
    · exact (hLq 0 (τp 1) (rp 1) (hrp 1)).1
    · exact (hLq 0 (τp 2) (rp 2) (hrp 2)).1
    · exact (hLq δ (τp 1) (rp 1) (hrp 1)).1
  have hjoint_q : Hq.JointlyConvexDiagonal hWq := fun p1 p2 t ht =>
    SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction Hq
      (SiteTensor.rawDiagonalJointConvexity ℚ) p1 (fun a => CATZero.segment hWq (p1 a) (p2 a) t) p2 t ht
      (fun a => by rw [dist_comm]; exact CATZero.segment_left hWq (p1 a) (p2 a) ht)
      (fun a => CATZero.segment_right hWq (p1 a) (p2 a) ht)
  have hflat := Hq.flatDiagonalLaw_chart hWq hjoint_q hCq heq_ S (Finset.insert_nonempty _ _) hSC
  have himg : S.image eq_ = {TangentCone.log hW q (w' 0), TangentCone.log hW q (w' 1),
      TangentCone.log hW q (w' 2), TangentCone.log hW q (srShift T hW up um (σ + δ) (w 1))} := by
    simp only [S, uq, vδ, Finset.image_insert, Finset.image_singleton, hlog_eq_q, hlog_shift_q]
  have hle_H : Hq.diagonal (S.image eq_) ≤
      H.diagonal {w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)} := by
    have h4 := hHq ![w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)]
    have hfin4 : ∀ {α : Type} (g : Fin 4 → α), Finset.univ.image g = {g 0, g 1, g 2, g 3} := fun g => by
      ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    rw [hfin4 (fun a => TangentCone.log hW q (![w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)] a)),
      hfin4 ![w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)]] at h4
    simpa [himg] using h4
  -- `Lq = L0` because all five Gram/pairing parameters are shift-invariant!
  have hLq_eq : Lq = L0 := by
    have hpc : Tq.pairing ep c = Tp0.pairing ep0 c0 := by
      simp only [c, c0, Tq.pairing_scale_right h1l, Tp0.pairing_scale_right h1l, li, li0]
      rw [(hlsq (hw' i)).2.2.2.1, (hls0 (hw i)).2.2.2.1,
        (sr_parallel_shift (hW := hW) hop hu1 (hw i) σ).2,
        (sr_parallel_shift (hW := hW) hop hu1 hPpar σ).2]; ring
    have hpx : Tq.pairing ep lk = Tp0.pairing ep0 lk0 := by
      simp only [lk, lk0]
      rw [(hlsq (hw' k)).2.2.2.1, (hls0 (hw k)).2.2.2.1,
        (sr_parallel_shift (hW := hW) hop hu1 (hw k) σ).2,
        (sr_parallel_shift (hW := hW) hop hu1 hPpar σ).2]; ring
    have hnc : Tq.normSq c = Tp0.normSq c0 := by
      rw [Tq.normSq_scale h1l, Tp0.normSq_scale h1l, TangentCone.normSq_log, TangentCone.normSq_log]
      have h := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw i) σ σ
      have hsq : dist q (w' i) ^ 2 = dist P (w i) ^ 2 := by linarith
      rw [hsq]
    have hnx : Tq.normSq lk = Tp0.normSq lk0 := by
      rw [TangentCone.normSq_log, TangentCone.normSq_log]
      have h := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw k) σ σ; linarith
    have hpxc : Tq.pairing c lk = Tp0.pairing c0 lk0 := by
      rw [Tq.pairing_scale_left h1l, Tp0.pairing_scale_left h1l]
      unfold ConeData.pairing
      rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log]
      have h1 := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw i) σ σ
      have h2 := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw k) σ σ
      have h3 := sr_dist_log_shift (hW := hW) hop hu1 hPpar (hw i) (hw k) σ
      have hd1 : dist q (w' i) ^ 2 = dist P (w i) ^ 2 := by linarith
      have hd2 : dist q (w' k) ^ 2 = dist P (w k) ^ 2 := by linarith
      rw [hd1, hd2, show dist li lk = dist li0 lk0 from h3]
    simp only [Lq, L0, hpc, hpx, hnc, hnx, hpxc]
  have hmw_tr : meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
      (Finset.insert_nonempty _ _) = meanWidth S (Finset.insert_nonempty _ _) := by
    have hS_eq : insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _) =
        S.image (fun v => v - u0 1) := by
      have huq_eq : ∀ a, uq a = u0 a := fun a => by simp only [uq, u0, hLq_eq]
      have hvδ_eq : vδ - u0 1 = δ • EuclideanSpace.single 0 1 := by
        rw [hvδ, huq_eq 1, add_sub_cancel_left]
      have hS_im : S.image (fun v => v - u0 1) = {p0, p1, p2, δ • EuclideanSpace.single 0 1} := by
        simp only [S, Finset.image_insert, Finset.image_singleton, huq_eq, hvδ_eq, p0, p1, p2]
      rw [hS_im]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    have hmw_eq : meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
        (Finset.insert_nonempty _ _) =
        meanWidth (S.image (fun v => v - u0 1)) (Finset.Nonempty.image (Finset.insert_nonempty _ _) _) := by
      congr 1
    rw [hmw_eq]
    unfold meanWidth
    congr 1
    have hsup_tr : ∀ u : EuclideanSpace ℝ (Fin 3),
        support (S.image (fun v => v - u0 1)) (Finset.Nonempty.image (Finset.insert_nonempty _ _) _) u =
          support S (Finset.insert_nonempty _ _) u - ⟪u, u0 1⟫ := by
      intro u
      unfold support
      rw [Finset.sup'_image]
      have hcomp : ((fun x => ⟪u, x⟫) ∘ (fun v => v - u0 1)) = fun v => ⟪u, v⟫ - ⟪u, u0 1⟫ := by
        ext v; simp [inner_sub_right]
      rw [hcomp]
      exact (Finset.apply_sup'_eq_sup'_comp (Finset.insert_nonempty _ _) (· - ⟪u, u0 1⟫)
        (fun a b => by simp [max_sub_sub_right])).symm
    have hmean0 : ∫ u : EuclideanSpace ℝ (Fin 3), ⟪u, u0 1⟫ ∂stdGaussian _ = 0 := by
      have hneg : Measure.map (fun u : EuclideanSpace ℝ (Fin 3) => -u) (stdGaussian _) = stdGaussian _ := by
        apply Measure.ext_of_charFun
        ext v
        rw [charFun_apply, integral_map measurable_neg.aemeasurable (by fun_prop)]
        have heq : (fun x : EuclideanSpace ℝ (Fin 3) => Complex.exp ((⟪-x, v⟫ : ℂ) * Complex.I)) =
            (fun x : EuclideanSpace ℝ (Fin 3) => Complex.exp ((⟪x, -v⟫ : ℂ) * Complex.I)) := by
          ext x; simp [inner_neg_left, inner_neg_right]
        rw [heq, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, norm_neg]
      have h1 : ∫ u : EuclideanSpace ℝ (Fin 3), ⟪u, u0 1⟫ ∂stdGaussian _ =
          ∫ u : EuclideanSpace ℝ (Fin 3), -⟪u, u0 1⟫ ∂stdGaussian _ := by
        conv_lhs => rw [← hneg]
        rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
        simp [inner_neg_left]
      rw [integral_neg] at h1; linarith
    simp_rw [hsup_tr]
    rw [integral_sub (integrable_support S _) ((IsGaussian.integrable_fun_id (μ := stdGaussian _)).inner_const _),
      hmean0, sub_zero]
  rw [hmw_tr, ← hflat]
  exact hle_H

set_option maxHeartbeats 2400000 in
/-- **Geometric Hemisphere Pair Bound** (`contacts.md` §3 lines 138–151, Appendix E.2 of Liu's
3SUM paper): for any two differentiability contacts `c₁, c₂` in a CAT(0) cone with a unit radial
splitting `(up, um)` and `H.diagonal (scale 2 '' {w 0, w 1, w 2}) ≤ 2`,
`w₊(c₁) + w₋(c₂) ≤ 1`. -/
theorem sr_hemisphere_pair_bound
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale2 : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {i1 j1 k1 i2 j2 k2 : Fin 3}
    (hij1 : i1 ≠ j1) (hik1 : i1 ≠ k1) (hjk1 : j1 ≠ k1)
    (hij2 : i2 ≠ j2) (hik2 : i2 ≠ k2) (hjk2 : j2 ≠ k2)
    {l1 l2 f1' f2' : ℝ} (hl10 : 0 < l1) (hl11 : l1 < 1) (hl20 : 0 < l2) (hl21 : l2 < 1)
    (hf1 : HasDerivAt (fun μ => dist (w k1) (CATZero.segment hW (w i1) (w j1) μ) ^ 2) f1' l1)
    (hf2 : HasDerivAt (fun μ => dist (w k2) (CATZero.segment hW (w i2) (w j2) μ) ^ 2) f2' l2) :
    let P1 := CATZero.segment hW (w i1) (w j1) l1
    let P2 := CATZero.segment hW (w i2) (w j2) l2
    let l0_1 := dist (TangentCone.log hW P1 (w 1)) (TangentCone.log hW P1 (w 2))
    let l1_1 := dist (TangentCone.log hW P1 (w 0)) (TangentCone.log hW P1 (w 2))
    let l2_1 := dist (TangentCone.log hW P1 (w 0)) (TangentCone.log hW P1 (w 1))
    let l0_2 := dist (TangentCone.log hW P2 (w 1)) (TangentCone.log hW P2 (w 2))
    let l1_2 := dist (TangentCone.log hW P2 (w 0)) (TangentCone.log hW P2 (w 2))
    let l2_2 := dist (TangentCone.log hW P2 (w 0)) (TangentCone.log hW P2 (w 1))
    (l0_1 + l1_1 + l2_1 + srPhi l0_1 l1_1 l2_1 z) / 4 +
      (l0_2 + l1_2 + l2_2 - srPhi l0_2 l1_2 l2_2 z) / 4 ≤ 1 := by
  intro P1 P2 l0_1 l1_1 l2_1 l0_2 l1_2 l2_2
  obtain ⟨p0, p1, p2, hp0, hp1, hp2, hd10, hd11, hd12, hmw1⟩ :=
    sr_contact_shifted_meanWidth H hop hu1 w hw hcoord hij1 hik1 hjk1 hl10 hl11 hf1
  obtain ⟨q0, q1, q2, hq0, hq1, hq2, hd20, hd21, hd22, hmw2⟩ :=
    sr_contact_shifted_meanWidth H hop hu1 w hw hcoord hij2 hik2 hjk2 hl20 hl21 hf2
  -- Express the target as `srHalfWidthPos {p0,p1,p2} + srHalfWidthNeg {q0,q1,q2} ≤ 1`.
  have hsum1 := sr_halfWidth_add p0 p1 p2
  have hsub1 := sr_halfWidth_sub p0 p1 p2 hz hp0 (by simp [hp1]) hp2
  have hsum2 := sr_halfWidth_add q0 q1 q2
  have hsub2 := sr_halfWidth_sub q0 q1 q2 hz hq0 (by simp [hq1]) hq2
  rw [hd10, hd11, hd12] at hsum1 hsub1
  rw [hd20, hd21, hd22] at hsum2 hsub2
  suffices hgoal : srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {q0, q1, q2} (Finset.insert_nonempty _ _) ≤ 1 by linarith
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

theorem sr_barycenter_divLoss_nonneg
    {Y : Type} [MetricSpace Y] (hY : CATZero Y)
    (H : SpectralPlacementPrices ℚ Y)
    (v : Fin 3 → Y) (hdiag : H.diagonal {v 0, v 1, v 2} ≤ 1)
    (p : Y) (m : Fin 3 → ℝ) (hm0 : ∀ i, 0 < m i) (hm1 : m 0 + m 1 + m 2 = 1)
    (hmin : ∀ y : Y, ∑ i, m i * dist p (v i) ^ 2 ≤ ∑ i, m i * dist y (v i) ^ 2)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e) (ht0 : ∀ a, 0 < t a)
    (hB0 : ∀ a, 0 < srBeta t m a)
    (hd_le_s : dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)) ≤ s 0 ∧
               dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)) ≤ s 1 ∧
               dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1)) ≤ s 2) :
    let r : Fin 3 → ℝ := fun a => dist p (v a)
    let d : Fin 3 → ℝ := ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))]
    let D := zbD m r d
    let E := fun a => s a ^ 2 - d a ^ 2
    (∀ a, 0 ≤ D a) ∧
    (∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      0 ≤ srDivLoss t m D E e k - t i * t j * srBeta t m k * E k) ∧
    (∀ k, 0 ≤ srDivLoss t m D E e k) := by
  intro r d D E
  have hY2 := TangentCone.catZero hY p
  set T2 := TangentCone.coneData hY p
  set w : Fin 3 → TangentCone hY p := fun a => TangentCone.log hY p (v a)
  obtain ⟨H2, hH2⟩ := zt_logPrices H hY p
  have hdiag2 : H2.diagonal {w 0, w 1, w 2} ≤ 1 := by
    have h := hH2 v; rw [zt_image_fin3, zt_image_fin3] at h; exact h.trans hdiag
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
  have hD_nonneg : ∀ a : Fin 3, 0 ≤ D a := fun a => by
    have hfv := zb_wpairing_cone hY p v m (fun i => (hm0 i).le) hmin (w a)
    have hEq : ∑ j, m j * T2.pairing (w a) (w j) = -D a := by
      simp only [D, zbD, neg_neg]
      exact Finset.sum_congr rfl fun j _ => by rw [hpair_G a j]; ring
    linarith
  have hB1 : ∀ (k i j : Fin 3), k ≠ i → k ≠ j → i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
      ∃ p0 q0 : ℝ, 0 ≤ p0 ∧ p0 ≤ d j ∧ 0 ≤ q0 ∧ q0 ≤ d i ∧ p0 + q0 + d k ≤ 2 ∧
        wi * (d j ^ 2 - 2 * D i / m k) + wj * (d i ^ 2 - 2 * D j / m k) ≤
          wi * p0 ^ 2 + wj * q0 ^ 2 := by
    intro k i j hki hkj hij wi wj hwi hwj
    have hW : 0 < wi + wj := by linarith
    set l := wj / (wi + wj)
    have hl0 : 0 < l := div_pos hwj hW
    have hl1 : l < 1 := (div_lt_one hW).mpr (by linarith)
    have hdiag_ijk : H2.diagonal {w i, w j, w k} ≤ 1 := by
      have hset : ({w i, w j, w k} : Finset _) = {w 0, w 1, w 2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> [fin_cases i; fin_cases j; fin_cases k] <;> simp
        · have hmem : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := fun a => by
            by_cases h1 : a = i; · exact Or.inl h1
            · by_cases h2 : a = j; · exact Or.inr (Or.inl h2)
              · right; right; ext
                have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hki; have := Fin.val_ne_of_ne hkj
                have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; omega
          rintro (rfl | rfl | rfl)
          · rcases hmem 0 with h | h | h <;> simp [h]
          · rcases hmem 1 with h | h | h <;> simp [h]
          · rcases hmem 2 with h | h | h <;> simp [h]
      rw [hset]; exact hdiag2
    obtain ⟨p0, q0, hp0, hp1, hq0, hq1, hpq2, hineq⟩ :=
      zt_tri_all hY2 H2 (w i) (w j) (w k) hdiag_ijk hl0 hl1
    have hd_pair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → dist (w a) (w b) = d c := by
      intro a b c hab hac hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
        (try contradiction) <;>
        simp only [d, w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
    have hd_ik : dist (w i) (w k) = d j := hd_pair i k j hki.symm hij hkj
    have hd_jk : dist (w j) (w k) = d i := hd_pair j k i hkj.symm hij.symm hki
    have hd_ij : dist (w i) (w j) = d k := hd_pair i j k hij hki.symm hkj.symm
    rw [hd_ik] at hp1; rw [hd_jk] at hq1; rw [hd_ij] at hpq2
    exact ⟨p0, q0, hp0, hp1, hq0, hq1, hpq2,
      sr_B1_from_chord hY v p m hm0 hmin hki hkj hij hwi hwj hineq⟩
  have hlam : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      0 ≤ srDivLoss t m D E e k - t i * t j * srBeta t m k * E k := by
    intro k i j hki hkj hij
    obtain ⟨p0, q0, hp0, hp1, hq0, hq1, hpq2, hineq⟩ :=
      hB1 k i j hki hkj hij (t i) (t j) (ht0 i) (ht0 j)
    have hlam0 := zb_lambda (s i) (s j) (s k) e (t i) (t j) (t k) (d i) (d j) (d k) (D i) (D j) (m k)
      p0 q0 (hs0 i) (hs0 j) (hs0 k) (hs1 i) (hs1 j) (hs1 k)
      (by fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp only [ne_eq, not_true_eq_false] at hki hkj hij <;> (try contradiction) <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> linarith) he0
      (ht i) (ht j) (ht k) (hm0 k)
      (by fin_cases i <;> simp [d, hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2])
      (by fin_cases j <;> simp [d, hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2])
      (by fin_cases k <;> simp [d, dist_nonneg])
      (by fin_cases k <;> simp [d, hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2])
      hp0 hp1 hq0 hq1 hpq2 hineq
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hki hkj hij <;> (try contradiction) <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, srDivLoss, zbLam, zbSig, E] at hlam0 ⊢ <;> linarith
  refine ⟨hD_nonneg, hlam, fun k => ?_⟩
  have hE0 : ∀ a, 0 ≤ E a := fun a => by
    fin_cases a <;> simp only [E, d, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
      nlinarith [hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2,
        dist_nonneg (x := w 1) (y := w 2), dist_nonneg (x := w 0) (y := w 2), dist_nonneg (x := w 0) (y := w 1)]
  fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · have h := hlam 0 1 2 (by decide) (by decide) (by decide)
    have : 0 ≤ t 1 * t 2 * srBeta t m 0 * E 0 := mul_nonneg (mul_nonneg (mul_nonneg (ht0 1).le (ht0 2).le) (hB0 0).le) (hE0 0)
    linarith
  · have h := hlam 1 0 2 (by decide) (by decide) (by decide)
    have : 0 ≤ t 0 * t 2 * srBeta t m 1 * E 1 := mul_nonneg (mul_nonneg (mul_nonneg (ht0 0).le (ht0 2).le) (hB0 1).le) (hE0 1)
    linarith
  · have h := hlam 2 0 1 (by decide) (by decide) (by decide)
    have : 0 ≤ t 0 * t 1 * srBeta t m 2 * E 2 := mul_nonneg (mul_nonneg (mul_nonneg (ht0 0).le (ht0 1).le) (hB0 2).le) (hE0 2)
    linarith

/-- Package of all differentiability contacts in a radially split tangent cone `(W, hW, w)`. -/
structure SrDiffContact {W : Type} [MetricSpace W] (hW : CATZero W) (w : Fin 3 → W) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  l : ℝ
  f' : ℝ
  hl0 : 0 < l
  hl1 : l < 1
  hf : HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l

/-- Chord-triangle inequality at a differentiability contact `P = [wi, wj](μ)` via opposite pairing. -/
theorem sr_contact_chord_le {W : Type} [MetricSpace W] (hW : CATZero W) (wi wj wk : W)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let P := CATZero.segment hW wi wj μ
    (1 - μ) * dist P wi ^ 2 + μ * dist P wj ^ 2 + dist P wk ^ 2 ≤
      (1 - μ) * dist (TangentCone.log hW P wi) (TangentCone.log hW P wk) ^ 2 +
      μ * dist (TangentCone.log hW P wj) (TangentCone.log hW P wk) ^ 2 := by
  intro P
  have hPi : dist P wi = μ * dist wi wj := by
    rw [dist_comm]; exact CATZero.segment_left hW wi wj ⟨hμ0.le, hμ1.le⟩
  have hPj : dist P wj = (1 - μ) * dist wi wj :=
    CATZero.segment_right hW wi wj ⟨hμ0.le, hμ1.le⟩
  set Tp := TangentCone.coneData hW P
  have hWp := TangentCone.catZero hW P
  set li := TangentCone.log hW P wi
  set lj := TangentCone.log hW P wj
  set lk := TangentCone.log hW P wk
  have hij_d : dist li lj = dist wi wj := by
    have e := TangentCone.log_dist_on_segment hW wi wj (v := μ) (s := 0) (u := 1)
      ⟨hμ0.le, hμ1.le⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [(CATZero.segment_spec hW wi wj).1, (CATZero.segment_spec hW wi wj).2.1] at e; exact e
  have hop_ij : Tp.Opposite (Tp.scale (1 - μ) li) (Tp.scale μ lj) := by
    have hni : Tp.normSq li = (μ * dist wi wj) ^ 2 := by rw [TangentCone.normSq_log, hPi]
    have hnj : Tp.normSq lj = ((1 - μ) * dist wi wj) ^ 2 := by rw [TangentCone.normSq_log, hPj]
    have hpij : Tp.pairing li lj = -(μ * (1 - μ) * dist wi wj ^ 2) := by
      unfold ConeData.pairing; rw [hni, hnj, hij_d]; ring
    exact ⟨by rw [Tp.normSq_scale (by linarith), Tp.normSq_scale hμ0.le, hni, hnj]; ring,
           by rw [Tp.pairing_scale (by linarith) hμ0.le, hpij, Tp.normSq_scale (by linarith), hni]; ring⟩
  have hlo := Tp.opposite_pairing hWp hop_ij lk
  rw [Tp.pairing_scale_left (by linarith), Tp.pairing_scale_left hμ0.le] at hlo
  unfold ConeData.pairing at hlo
  rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, hPi, hPj] at hlo
  rw [hPi, hPj]; linarith

/-- Modified-triangle inequality `(A_τ, B_τ, J_τ)` and `z ≤ l₁` at a differentiability contact. -/
theorem sr_contact_tri_ineq {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℚ W) {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a)) {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    (c : SrDiffContact hW w) :
    let P := CATZero.segment hW (w c.i) (w c.j) c.l
    let l0 := dist (TangentCone.log hW P (w 1)) (TangentCone.log hW P (w 2))
    let l1 := dist (TangentCone.log hW P (w 0)) (TangentCone.log hW P (w 2))
    let l2 := dist (TangentCone.log hW P (w 0)) (TangentCone.log hW P (w 1))
    z ≤ l1 ∧ ∀ τ ∈ Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - τ ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - τ ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - τ ^ 2 * z ^ 2 / 4) := by
  intro P l0 l1 l2
  obtain ⟨p0_, p1_, p2_, hp0_, hp1_, hp2_, hd12, hd02, hd01, _⟩ :=
    sr_contact_shifted_meanWidth H hop hu1 w hw hcoord c.hij c.hik c.hjk c.hl0 c.hl1 c.hf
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

end HemispherePairBound

end Modular
end APSPResearch
