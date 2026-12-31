/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactCorner of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGeom
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — Corner Test, Retained-Side, and Farkas (ModSrContactCorner)

Formalization of `contacts.md` §4:

* `srF_monoOn`, `srF_concaveOn`: monotonicity and concavity of
  `Fᵢ(x) = min(x, sᵢ) (2 sᵢ - min(x, sᵢ)) / (e tᵢ)` on `[0, ∞)`.
* `sr_corner_plus`, `sr_corner_minus`: 5-vertex corner test implying
  `∑ (1 - Wᵢ) Fᵢ(xᵢ) ≥ 1` on the polyhedron (4).
* `sr_hinge_axis`, `sr_hinge_mixed`, `sr_hinge_clipped`: sufficiency of `contacts.py`'s `hinge`
  bounds for all 5 vertices and the two clipped corners (`x₀ ≥ 0.245` or `x₂ ≥ 0.245`).
* `sr_retained_loss_id`, `sr_retained_side`: retained-side inequality (6) from (B.1) and (5).
* `sr_farkas_contradiction`: Farkas contradiction from `M Y ≥ b`, `B · Y ≤ C'`, `Y ≥ 0`.
-/

namespace APSPResearch
namespace Modular

open Classical

section CornerTest

/-- `F(x) = min(x, s) · (2 s - min(x, s)) / (e t)` on `[0, ∞)` (constant for `x ≥ s`). -/
noncomputable def srF (s e t x : ℝ) : ℝ :=
  min x s * (2 * s - min x s) / (e * t)

theorem srF_eq_of_le {s e t x : ℝ} (hxs : x ≤ s) :
    srF s e t x = x * (2 * s - x) / (e * t) := by
  simp only [srF, min_eq_left hxs]

theorem srF_eq_sq_sub (s e t x : ℝ) :
    srF s e t x = (s ^ 2 - max 0 (s - x) ^ 2) / (e * t) := by
  unfold srF
  rcases le_total x s with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem srF_monoOn {s e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    MonotoneOn (srF s e t) (Set.Ici 0) := by
  intro x _ y _ hxy
  rw [srF_eq_sq_sub, srF_eq_sq_sub]
  apply div_le_div_of_nonneg_right _ (mul_pos he ht).le
  have h1 : 0 ≤ max 0 (s - y) := le_max_left _ _
  have h2 : max 0 (s - y) ≤ max 0 (s - x) := max_le_max_left 0 (by linarith)
  nlinarith

theorem srF_concaveOn {s e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ConcaveOn ℝ (Set.Ici 0) (srF s e t) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, srF_eq_sq_sub]
  have het : 0 < e * t := mul_pos he ht
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ het.le
  set u := max 0 (s - x)
  set v := max 0 (s - y)
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have hcomb : max 0 (s - (a * x + b * y)) ≤ a * u + b * v := by
    apply max_le (by positivity)
    have h1 : s - x ≤ u := le_max_right _ _
    have h2 : s - y ≤ v := le_max_right _ _
    have hs : s = a * s + b * s := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hsq : max 0 (s - (a * x + b * y)) ^ 2 ≤ (a * u + b * v) ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (s - (a * x + b * y))]) hcomb
  have hconv : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))
    linarith
  have hs2 : a * s ^ 2 + b * s ^ 2 = s ^ 2 := by rw [← add_mul, hab, one_mul]
  linarith

/-- Concavity of the weighted sum `Φ(x) = ∑ (1 - Wᵢ) Fᵢ(xᵢ)` on `ℝ³≥0` when `Wᵢ ≤ 1`. -/
theorem sr_weightedF_convex_comb
    (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {n : ℕ} (α : Fin n → ℝ) (V : Fin n → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hα0 : ∀ m, 0 ≤ α m) (hα1 : ∑ m, α m = 1)
    (hV0 : ∀ m i, 0 ≤ V m i) (hx0 : ∀ i, 0 ≤ x i)
    (hle : ∀ i, ∑ m, α m * V m i ≤ x i)
    (hvert : ∀ m, 1 ≤ ∑ i : Fin 3, (1 - W i) * srF (s i) e (t i) (V m i)) :
    1 ≤ ∑ i : Fin 3, (1 - W i) * srF (s i) e (t i) (x i) := by
  have hconc : ∀ i : Fin 3,
      ∑ m, α m * srF (s i) e (t i) (V m i) ≤ srF (s i) e (t i) (∑ m, α m * V m i) := by
    intro i
    have hc := (srF_concaveOn (s := s i) he (ht i)).le_map_sum
      (t := Finset.univ) (w := α) (p := fun m => V m i)
      (fun m _ => hα0 m) hα1 (fun m _ => hV0 m i)
    simpa [smul_eq_mul] using hc
  have hmono : ∀ i : Fin 3,
      srF (s i) e (t i) (∑ m, α m * V m i) ≤ srF (s i) e (t i) (x i) := fun i =>
    srF_monoOn he (ht i)
      (Finset.sum_nonneg fun m _ => mul_nonneg (hα0 m) (hV0 m i)) (hx0 i) (hle i)
  calc (1 : ℝ) = ∑ m, α m * 1 := by simp [hα1]
    _ ≤ ∑ m, α m * (∑ i : Fin 3, (1 - W i) * srF (s i) e (t i) (V m i)) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hvert m) (hα0 m)
    _ = ∑ i : Fin 3, (1 - W i) * (∑ m, α m * srF (s i) e (t i) (V m i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ i : Fin 3, (1 - W i) * srF (s i) e (t i) (x i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ((hconc i).trans (hmono i)) (by linarith [hW i])

set_option maxHeartbeats 1200000 in
/-- **5-vertex corner test (positive case `σ = +1`)** (`contacts.md` §4 lines 205–219). -/
theorem sr_corner_plus
    (s t W : Fin 3 → ℝ) (e a_ b0 T : ℝ)
    (he : 0 < e) (hs0 : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    (ha0 : 0 < a_) (ha1 : a_ < 1) (hb0 : 0 < b0) (hb1 : b0 < 1)
    (hT0 : b0 * e < T) (hT1 : T < e)
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hY : e ≤ x 0 + x 1 + x 2)
    (hL : a_ * (x 0 + b0 * x 1 - x 2 - T) ≤ x 0 + x 1 + x 2 - e)
    (hV0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) (e + a_ * (e - T) / (1 - a_)))
    (hV1 : 1 ≤ (1 - W 1) * srF (s 1) e (t 1) e)
    (hV2 : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) e)
    (hVp : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) ((T - b0 * e) / (1 - b0)) +
               (1 - W 1) * srF (s 1) e (t 1) ((e - T) / (1 - b0)))
    (hVq : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) ((T + e) / 2) +
               (1 - W 2) * srF (s 2) e (t 2) ((e - T) / 2)) :
    1 ≤ ∑ i : Fin 3, (1 - W i) * srF (s i) e (t i) (x i) := by
  set r0 := a_ * (e - T) / (1 - a_)
  set p := (T - b0 * e) / (1 - b0)
  set pc := (e - T) / (1 - b0)
  set q1 := (T + e) / 2
  set qc := (e - T) / 2
  have hTpos : 0 < T := lt_trans (mul_pos hb0 he) hT0
  have hr0 : 0 < r0 := div_pos (mul_pos ha0 (by linarith)) (by linarith)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hpc : 0 < pc := div_pos (by linarith) (by linarith)
  have hq1 : 0 < q1 := by simp only [q1]; linarith
  have hqc : 0 < qc := by simp only [qc]; linarith
  have hppc : p + pc = e := by simp only [p, pc]; field_simp [show 1 - b0 ≠ 0 by linarith]; ring
  have hqqc : q1 + qc = e := by simp only [q1, qc]; ring
  have hF0 : ∀ i, srF (s i) e (t i) 0 = 0 := fun i => by
    unfold srF; rw [min_eq_left (hs0 i)]; ring
  set c := e - a_ * T
  have hc : 0 < c := by simp only [c]; nlinarith
  set L1 := x 0 + x 1 + x 2
  set L2 := (1 - a_) * x 0 + (1 - a_ * b0) * x 1 + (1 + a_) * x 2
  have hL1 : e ≤ L1 := hY
  have hL2 : c ≤ L2 := by simp only [L2, c]; linarith
  have hL1p : 0 < L1 := lt_of_lt_of_le he hL1
  have hL2p : 0 < L2 := lt_of_lt_of_le hc hL2
  set κ := max (e / L1) (c / L2) with hκdef
  have hκ0 : 0 < κ := lt_of_lt_of_le (div_pos he hL1p) (le_max_left _ _)
  have hκ1 : κ ≤ 1 := max_le ((div_le_one hL1p).mpr hL1) ((div_le_one hL2p).mpr hL2)
  set u : Fin 3 → ℝ := fun i => κ * x i
  have hu0 : ∀ i, 0 ≤ u i := fun i => mul_nonneg hκ0.le (hx0 i)
  have hux : ∀ i, u i ≤ x i := fun i => mul_le_of_le_one_left (hx0 i) hκ1
  have huL1 : e ≤ u 0 + u 1 + u 2 := by
    have : u 0 + u 1 + u 2 = κ * L1 := by simp only [u, L1]; ring
    rw [this]; exact (div_le_iff₀ hL1p).mp (le_max_left _ _)
  have huL2 : c ≤ (1 - a_) * u 0 + (1 - a_ * b0) * u 1 + (1 + a_) * u 2 := by
    have : (1 - a_) * u 0 + (1 - a_ * b0) * u 1 + (1 + a_) * u 2 = κ * L2 := by
      simp only [u, L2]; ring
    rw [this]; exact (div_le_iff₀ hL2p).mp (le_max_right _ _)
  rcases max_choice (e / L1) (c / L2) with hκeq | hκeq
  · have hu1 : u 0 + u 1 + u 2 = e := by
      have : u 0 + u 1 + u 2 = κ * L1 := by simp only [u, L1]; ring
      rw [this, hκdef, hκeq, div_mul_cancel₀ _ hL1p.ne']
    have hseg : 1 ≤ u 1 / pc + u 2 / qc := by
      have hsub : e - T ≤ (1 - b0) * u 1 + 2 * u 2 := by nlinarith [huL2, hu1]
      have : u 1 / pc + u 2 / qc = ((1 - b0) * u 1 + 2 * u 2) / (e - T) := by
        simp only [pc, qc]; field_simp [show e - T ≠ 0 by linarith, show 1 - b0 ≠ 0 by linarith]
      rw [this, one_le_div (by linarith)]
      exact hsub
    set D := p * (u 1 / pc) + q1 * (u 2 / qc)
    have hDu : u 0 ≤ D := by
      have : D = e * (u 1 / pc + u 2 / qc) - u 1 - u 2 := by
        simp only [D]
        have hp' : p = e - pc := by linarith
        have hq' : q1 = e - qc := by linarith
        rw [hp', hq']; field_simp [hpc.ne', hqc.ne']; ring
      nlinarith
    set θ : ℝ := if D = 0 then 0 else u 0 / D
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with hD0
      · exact le_rfl
      · exact div_nonneg (hu0 0) (by linarith [hu0 0])
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; split_ifs with hD0
      · exact zero_le_one
      · have hDp : 0 < D := lt_of_le_of_ne (by linarith [hu0 0]) (Ne.symm hD0)
        exact (div_le_one hDp).mpr hDu
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hθD : θ * D = u 0 := by
      dsimp only [θ]; split_ifs with hD0
      · linarith [hu0 0]
      · exact div_mul_cancel₀ _ hD0
    let V : Fin 4 → Fin 3 → ℝ :=
      ![![p, pc, 0], ![q1, 0, qc], ![0, e, 0], ![0, 0, e]]
    let α : Fin 4 → ℝ :=
      ![θ * (u 1 / pc), θ * (u 2 / qc), (1 - θ) * (u 1 / e), (1 - θ) * (u 2 / e)]
    have hcomb : ∀ i : Fin 3, ∑ m : Fin 4, α m * V m i = u i := by
      intro i; fin_cases i <;> simp [Fin.sum_univ_four, α, V]
      · linear_combination hθD
      · field_simp [hpc.ne', he.ne']; ring
      · field_simp [hqc.ne', he.ne']; ring
    have hα1 : ∑ m : Fin 4, α m = 1 := by
      have hs : ∑ m : Fin 4, α m * (V m 0 + V m 1 + V m 2) = e := by
        have : ∑ m : Fin 4, α m * (V m 0 + V m 1 + V m 2) =
            (∑ m, α m * V m 0) + (∑ m, α m * V m 1) + (∑ m, α m * V m 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [this, hcomb 0, hcomb 1, hcomb 2, hu1]
      have hVe : ∀ m : Fin 4, V m 0 + V m 1 + V m 2 = e := by
        intro m; fin_cases m <;> simp [V] <;> linarith
      simp_rw [hVe, ← Finset.sum_mul] at hs
      exact mul_right_cancel₀ he.ne' (by linarith)
    have hu1_0 : 0 ≤ u 1 := hu0 1
    have hu2_0 : 0 ≤ u 2 := hu0 2
    refine sr_weightedF_convex_comb s t W e he ht hW α V x ?_ hα1 ?_ hx0
      (fun i => (hcomb i).le.trans (hux i)) ?_
    · intro m; fin_cases m <;> simp [α] <;> positivity
    · intro m i; fin_cases m <;> fin_cases i <;> simp [V] <;> linarith
    · intro m; fin_cases m <;>
        simp [Fin.sum_univ_three, V, hF0] <;>
        first | exact hVp | exact hVq | exact hV1 | exact hV2
  · have hu2 : (1 - a_) * u 0 + (1 - a_ * b0) * u 1 + (1 + a_) * u 2 = c := by
      have : (1 - a_) * u 0 + (1 - a_ * b0) * u 1 + (1 + a_) * u 2 = κ * L2 := by
        simp only [u, L2]; ring
      rw [this, hκdef, hκeq, div_mul_cancel₀ _ hL2p.ne']
    let V : Fin 3 → Fin 3 → ℝ := ![![e + r0, 0, 0], ![p, pc, 0], ![q1, 0, qc]]
    let α : Fin 3 → ℝ := ![1 - u 1 / pc - u 2 / qc, u 1 / pc, u 2 / qc]
    have hα0_0 : 0 ≤ 1 - u 1 / pc - u 2 / qc := by
      have hsub : (1 - b0) * u 1 + 2 * u 2 ≤ e - T := by nlinarith [huL1, hu2]
      have : u 1 / pc + u 2 / qc = ((1 - b0) * u 1 + 2 * u 2) / (e - T) := by
        simp only [pc, qc]; field_simp [show e - T ≠ 0 by linarith, show 1 - b0 ≠ 0 by linarith]
      have hle1 : u 1 / pc + u 2 / qc ≤ 1 := by
        rw [this, div_le_one (by linarith)]; exact hsub
      linarith
    have hcomb : ∀ i : Fin 3, ∑ m : Fin 3, α m * V m i = u i := by
      intro i; fin_cases i <;> simp [Fin.sum_univ_three, α, V]
      · apply mul_left_cancel₀ (show 1 - a_ ≠ 0 by linarith)
        have he1 : (1 - a_) * (e + r0) = c := by
          clear * - ha1; simp only [r0, c]; field_simp [show 1 - a_ ≠ 0 by linarith]; ring
        have he2 : (1 - a_) * p + (1 - a_ * b0) * pc = c := by
          clear * - hb1; simp only [p, pc, c]; field_simp [show 1 - b0 ≠ 0 by linarith]; ring
        have he3 : (1 - a_) * q1 + (1 + a_) * qc = c := by
          simp only [q1, qc, c]; ring
        have hlhs : (1 - a_) * ((1 - u 1 / pc - u 2 / qc) * (e + r0) + u 1 / pc * p + u 2 / qc * q1) =
            (1 - u 1 / pc - u 2 / qc) * ((1 - a_) * (e + r0)) +
              u 1 / pc * ((1 - a_) * p) + u 2 / qc * ((1 - a_) * q1) := by ring
        rw [hlhs, he1, show (1 - a_) * p = c - (1 - a_ * b0) * pc by linarith,
          show (1 - a_) * q1 = c - (1 + a_) * qc by linarith]
        have h1 : u 1 / pc * (c - (1 - a_ * b0) * pc) = u 1 / pc * c - (1 - a_ * b0) * u 1 := by
          clear * - hpc; field_simp [hpc.ne']
        have h2 : u 2 / qc * (c - (1 + a_) * qc) = u 2 / qc * c - (1 + a_) * u 2 := by
          clear * - hqc; field_simp [hqc.ne']
        clear * - h1 h2 hu2; linarith
      · clear * - hpc; field_simp [hpc.ne']
      · clear * - hqc; field_simp [hqc.ne']
    have hu1_0 : 0 ≤ u 1 := hu0 1
    have hu2_0 : 0 ≤ u 2 := hu0 2
    refine sr_weightedF_convex_comb s t W e he ht hW α V x ?_ ?_ ?_ hx0
      (fun i => (hcomb i).le.trans (hux i)) ?_
    · intro m; fin_cases m <;> simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one,
        Fin.reduceFinMk]
      · exact hα0_0
      · exact div_nonneg hu1_0 hpc.le
      · exact div_nonneg hu2_0 hqc.le
    · simp only [Fin.sum_univ_three, α, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · intro m i; fin_cases m <;> fin_cases i <;>
        simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        first | exact le_rfl | linarith [he, hr0, hp, hpc, hq1, hqc]
    · intro m; fin_cases m <;>
        simp only [Fin.sum_univ_three, V, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one,
          Fin.reduceFinMk, hF0, mul_zero, add_zero] <;>
        first | exact hV0 | exact hVp | exact hVq

set_option maxHeartbeats 1200000 in
/-- **5-vertex corner test (negative case `σ = -1`)** (`contacts.md` §4 lines 205–219). -/
theorem sr_corner_minus
    (s t W : Fin 3 → ℝ) (e a_ b0 T : ℝ)
    (he : 0 < e) (hs0 : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    (ha0 : 0 < a_) (ha1 : a_ < 1) (hb0 : 0 < b0) (hb1 : b0 < 1)
    (hT0 : b0 * e < T) (hT1 : T < e)
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hY : e ≤ x 0 + x 1 + x 2)
    (hL : -a_ * (x 0 + b0 * x 1 - x 2 - T) ≤ x 0 + x 1 + x 2 - e)
    (hV0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) e)
    (hV1 : 1 ≤ (1 - W 1) * srF (s 1) e (t 1) (e + a_ * (T - b0 * e) / (1 + a_ * b0)))
    (hV2 : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (e + a_ * (e + T) / (1 - a_)))
    (hVp : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) ((T - b0 * e) / (1 - b0)) +
               (1 - W 1) * srF (s 1) e (t 1) ((e - T) / (1 - b0)))
    (hVq : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) ((T + e) / 2) +
               (1 - W 2) * srF (s 2) e (t 2) ((e - T) / 2)) :
    1 ≤ ∑ i : Fin 3, (1 - W i) * srF (s i) e (t i) (x i) := by
  set r1 := a_ * (T - b0 * e) / (1 + a_ * b0)
  set r2 := a_ * (e + T) / (1 - a_)
  set p := (T - b0 * e) / (1 - b0)
  set pc := (e - T) / (1 - b0)
  set q1 := (T + e) / 2
  set qc := (e - T) / 2
  have hTpos : 0 < T := lt_trans (mul_pos hb0 he) hT0
  have hr1 : 0 < r1 := div_pos (mul_pos ha0 (by linarith)) (by positivity)
  have hr2 : 0 < r2 := div_pos (mul_pos ha0 (by linarith)) (by linarith)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hpc : 0 < pc := div_pos (by linarith) (by linarith)
  have hq1 : 0 < q1 := by simp only [q1]; linarith
  have hqc : 0 < qc := by simp only [qc]; linarith
  have hppc : p + pc = e := by simp only [p, pc]; field_simp [show 1 - b0 ≠ 0 by linarith]; ring
  have hqqc : q1 + qc = e := by simp only [q1, qc]; ring
  have hF0 : ∀ i, srF (s i) e (t i) 0 = 0 := fun i => by
    unfold srF; rw [min_eq_left (hs0 i)]; ring
  set c := e + a_ * T
  have hc : 0 < c := by simp only [c]; positivity
  set L1 := x 0 + x 1 + x 2
  set L2 := (1 + a_) * x 0 + (1 + a_ * b0) * x 1 + (1 - a_) * x 2
  have hL1 : e ≤ L1 := hY
  have hL2 : c ≤ L2 := by simp only [L2, c]; linarith
  have hL1p : 0 < L1 := lt_of_lt_of_le he hL1
  have hL2p : 0 < L2 := lt_of_lt_of_le hc hL2
  set κ := max (e / L1) (c / L2) with hκdef
  have hκ0 : 0 < κ := lt_of_lt_of_le (div_pos he hL1p) (le_max_left _ _)
  have hκ1 : κ ≤ 1 := max_le ((div_le_one hL1p).mpr hL1) ((div_le_one hL2p).mpr hL2)
  set u : Fin 3 → ℝ := fun i => κ * x i
  have hu0 : ∀ i, 0 ≤ u i := fun i => mul_nonneg hκ0.le (hx0 i)
  have hux : ∀ i, u i ≤ x i := fun i => mul_le_of_le_one_left (hx0 i) hκ1
  have huL1 : e ≤ u 0 + u 1 + u 2 := by
    have : u 0 + u 1 + u 2 = κ * L1 := by simp only [u, L1]; ring
    rw [this]; exact (div_le_iff₀ hL1p).mp (le_max_left _ _)
  have huL2 : c ≤ (1 + a_) * u 0 + (1 + a_ * b0) * u 1 + (1 - a_) * u 2 := by
    have : (1 + a_) * u 0 + (1 + a_ * b0) * u 1 + (1 - a_) * u 2 = κ * L2 := by
      simp only [u, L2]; ring
    rw [this]; exact (div_le_iff₀ hL2p).mp (le_max_right _ _)
  have hu1_0 : 0 ≤ u 1 := hu0 1
  have hu2_0 : 0 ≤ u 2 := hu0 2
  rcases max_choice (e / L1) (c / L2) with hκeq | hκeq
  · have hu1 : u 0 + u 1 + u 2 = e := by
      have : u 0 + u 1 + u 2 = κ * L1 := by simp only [u, L1]; ring
      rw [this, hκdef, hκeq, div_mul_cancel₀ _ hL1p.ne']
    have hle1 : u 1 / pc + u 2 / qc ≤ 1 := by
      have hsub : (1 - b0) * u 1 + 2 * u 2 ≤ e - T := by nlinarith [huL2, hu1]
      have : u 1 / pc + u 2 / qc = ((1 - b0) * u 1 + 2 * u 2) / (e - T) := by
        simp only [pc, qc]; field_simp [show e - T ≠ 0 by linarith, show 1 - b0 ≠ 0 by linarith]
      rw [this, div_le_one (by linarith)]; exact hsub
    let V : Fin 3 → Fin 3 → ℝ := ![![e, 0, 0], ![p, pc, 0], ![q1, 0, qc]]
    let α : Fin 3 → ℝ := ![1 - u 1 / pc - u 2 / qc, u 1 / pc, u 2 / qc]
    have hcomb : ∀ i : Fin 3, ∑ m : Fin 3, α m * V m i = u i := by
      intro i; fin_cases i <;> simp [Fin.sum_univ_three, α, V]
      · have hp' : p = e - pc := by linarith
        have hq' : q1 = e - qc := by linarith
        rw [hp', hq']; field_simp [hpc.ne', hqc.ne']
        clear * - hu1; linear_combination (-(pc * qc)) * hu1
      · clear * - hpc; field_simp [hpc.ne']
      · clear * - hqc; field_simp [hqc.ne']
    refine sr_weightedF_convex_comb s t W e he ht hW α V x ?_ ?_ ?_ hx0
      (fun i => (hcomb i).le.trans (hux i)) ?_
    · intro m; fin_cases m <;> simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one,
        Fin.reduceFinMk]
      · linarith
      · exact div_nonneg hu1_0 hpc.le
      · exact div_nonneg hu2_0 hqc.le
    · simp only [Fin.sum_univ_three, α, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · intro m i; fin_cases m <;> fin_cases i <;>
        simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        first | exact le_rfl | linarith [he, hp, hpc, hq1, hqc]
    · intro m; fin_cases m <;>
        simp only [Fin.sum_univ_three, V, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one,
          Fin.reduceFinMk, hF0, mul_zero, add_zero] <;>
        first | exact hV0 | exact hVp | exact hVq
  · have hu2 : (1 + a_) * u 0 + (1 + a_ * b0) * u 1 + (1 - a_) * u 2 = c := by
      have : (1 + a_) * u 0 + (1 + a_ * b0) * u 1 + (1 - a_) * u 2 = κ * L2 := by
        simp only [u, L2]; ring
      rw [this, hκdef, hκeq, div_mul_cancel₀ _ hL2p.ne']
    have hseg : 1 ≤ u 1 / pc + u 2 / qc := by
      have hsub : e - T ≤ (1 - b0) * u 1 + 2 * u 2 := by nlinarith [huL1, hu2]
      have : u 1 / pc + u 2 / qc = ((1 - b0) * u 1 + 2 * u 2) / (e - T) := by
        simp only [pc, qc]; field_simp [show e - T ≠ 0 by linarith, show 1 - b0 ≠ 0 by linarith]
      rw [this, one_le_div (by linarith)]; exact hsub
    have he1 : (1 + a_) * p + (1 + a_ * b0) * pc = c := by
      simp only [p, pc, c]; field_simp [show 1 - b0 ≠ 0 by linarith]; ring
    have he2 : (1 + a_) * q1 + (1 - a_) * qc = c := by
      simp only [q1, qc, c]; ring
    have he3 : (1 + a_ * b0) * (e + r1) = c := by
      simp only [r1, c]; field_simp [show 1 + a_ * b0 ≠ 0 by positivity]; ring
    have he4 : (1 - a_) * (e + r2) = c := by
      simp only [r2, c]; field_simp [show 1 - a_ ≠ 0 by linarith]; ring
    set D := p * (u 1 / pc) + q1 * (u 2 / qc)
    have hDu : u 0 ≤ D := by
      have h1 : (1 + a_) * D = c * (u 1 / pc + u 2 / qc - 1) + (1 + a_) * u 0 := by
        have hp' : (1 + a_) * p = c - (1 + a_ * b0) * pc := by linarith
        have hq' : (1 + a_) * q1 = c - (1 - a_) * qc := by linarith
        have hstep : (1 + a_) * D = u 1 / pc * ((1 + a_) * p) + u 2 / qc * ((1 + a_) * q1) := by
          simp only [D]; ring
        rw [hstep, hp', hq']
        have k1 : u 1 / pc * (c - (1 + a_ * b0) * pc) = u 1 / pc * c - (1 + a_ * b0) * u 1 := by
          clear * - hpc; field_simp [hpc.ne']
        have k2 : u 2 / qc * (c - (1 - a_) * qc) = u 2 / qc * c - (1 - a_) * u 2 := by
          clear * - hqc; field_simp [hqc.ne']
        clear * - k1 k2 hu2; linarith
      clear * - ha0 hc hseg h1; nlinarith
    set θ : ℝ := if D = 0 then 0 else u 0 / D
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with hD0
      · exact le_rfl
      · exact div_nonneg (hu0 0) (by linarith [hu0 0])
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; split_ifs with hD0
      · exact zero_le_one
      · have hDp : 0 < D := lt_of_le_of_ne (by linarith [hu0 0]) (Ne.symm hD0)
        exact (div_le_one hDp).mpr hDu
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hθD : θ * D = u 0 := by
      dsimp only [θ]; split_ifs with hD0
      · linarith [hu0 0]
      · exact div_mul_cancel₀ _ hD0
    let V : Fin 4 → Fin 3 → ℝ :=
      ![![p, pc, 0], ![q1, 0, qc], ![0, e + r1, 0], ![0, 0, e + r2]]
    let α : Fin 4 → ℝ :=
      ![θ * (u 1 / pc), θ * (u 2 / qc), (1 - θ) * (u 1 / (e + r1)), (1 - θ) * (u 2 / (e + r2))]
    have hcomb : ∀ i : Fin 3, ∑ m : Fin 4, α m * V m i = u i := by
      intro i; fin_cases i <;> simp [Fin.sum_univ_four, α, V]
      · linear_combination hθD
      · field_simp [hpc.ne', show e + r1 ≠ 0 by linarith]; ring
      · field_simp [hqc.ne', show e + r2 ≠ 0 by linarith]; ring
    have hα1 : ∑ m : Fin 4, α m = 1 := by
      have hs : ∑ m : Fin 4, α m * ((1 + a_) * V m 0 + (1 + a_ * b0) * V m 1 + (1 - a_) * V m 2) = c := by
        have : ∑ m : Fin 4, α m * ((1 + a_) * V m 0 + (1 + a_ * b0) * V m 1 + (1 - a_) * V m 2) =
            (1 + a_) * (∑ m, α m * V m 0) + (1 + a_ * b0) * (∑ m, α m * V m 1) +
              (1 - a_) * (∑ m, α m * V m 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [this, hcomb 0, hcomb 1, hcomb 2, hu2]
      have hVc : ∀ m : Fin 4, (1 + a_) * V m 0 + (1 + a_ * b0) * V m 1 + (1 - a_) * V m 2 = c := by
        intro m; fin_cases m <;> simp [V] <;> linarith [he1, he2, he3, he4]
      simp_rw [hVc, ← Finset.sum_mul] at hs
      exact mul_right_cancel₀ hc.ne' (by linarith)
    refine sr_weightedF_convex_comb s t W e he ht hW α V x ?_ hα1 ?_ hx0
      (fun i => (hcomb i).le.trans (hux i)) ?_
    · intro m; fin_cases m <;> simp [α] <;> positivity
    · intro m i; fin_cases m <;> fin_cases i <;> simp [V] <;> linarith
    · intro m; fin_cases m <;> simp [Fin.sum_univ_three, V, hF0] <;>
        first | exact hVp | exact hVq | exact hV1 | exact hV2

/-- **`hinge` axis check** (`contacts.md` §4 lines 222–224):
if `W ≤ u / (1 + u)` where `u = r (t - e - r) / (e t)` and `0 ≤ r`, `e + r ≤ s`,
then `(1 - W) F(e + r) ≥ 1`. -/
theorem sr_hinge_axis (s e t r W : ℝ) (he : 0 < e) (ht : 0 < t) (hts : t = 2 * s - e)
    (hr0 : 0 ≤ r) (hrs : e + r ≤ s)
    (hW : W ≤ (r * (t - e - r) / (e * t)) / (1 + r * (t - e - r) / (e * t))) :
    1 ≤ (1 - W) * srF s e t (e + r) := by
  rw [srF_eq_of_le hrs]
  set u := r * (t - e - r) / (e * t)
  have hF : (e + r) * (2 * s - (e + r)) / (e * t) = 1 + u := by
    simp only [u]; rw [show 2 * s - (e + r) = t - r by linarith]; field_simp; ring
  have h1u : 0 < 1 + u := by
    rw [← hF]
    have : 0 < 2 * s - (e + r) := by linarith
    positivity
  rw [hF]
  have h1 : 1 - W ≥ 1 / (1 + u) := by
    have : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp [h1u.ne']; ring
    linarith
  have := mul_le_mul_of_nonneg_right h1 h1u.le
  rwa [one_div_mul_cancel h1u.ne'] at this

/-- **`hinge` mixed-face check** (`contacts.md` §4 lines 224–231):
if `Wᵢ ≤ (v / (1 + v / tᵢ)) (1/t₀ + 1/tᵢ - W₀ (1/vc + 1/t₀))` where `v + vc = e`,
then `(1 - W₀) F₀(v) + (1 - Wᵢ) Fᵢ(vc) ≥ 1`. -/
theorem sr_hinge_mixed (s0 si e t0 ti v vc W0 Wi : ℝ)
    (_he : 0 < e) (ht0 : 0 < t0) (hti : 0 < ti)
    (hts0 : t0 = 2 * s0 - e) (htsi : ti = 2 * si - e)
    (hv : 0 < v) (hvc : 0 < vc) (hsum : v + vc = e)
    (hvs0 : v ≤ s0) (hvcsi : vc ≤ si)
    (hWi : Wi ≤ v * (1 / t0 + 1 / ti - W0 * (1 / vc + 1 / t0)) / (1 + v / ti)) :
    1 ≤ (1 - W0) * srF s0 e t0 v + (1 - Wi) * srF si e ti vc := by
  rw [srF_eq_of_le hvs0, srF_eq_of_le hvcsi]
  have hden : 0 < 1 + v / ti := by positivity
  have h1 : Wi * (1 + v / ti) ≤ v * (1 / t0 + 1 / ti - W0 * (1 / vc + 1 / t0)) :=
    (le_div_iff₀ hden).mp hWi
  have key2 : (1 - W0) * (v * (t0 + vc) / ((v + vc) * t0)) +
      (1 - Wi) * (vc * (ti + v) / ((v + vc) * ti)) - 1 =
      (vc / (v + vc)) * (v * (1 / t0 + 1 / ti - W0 * (1 / vc + 1 / t0)) - Wi * (1 + v / ti)) := by
    field_simp [show v + vc ≠ 0 by linarith]
    ring
  rw [show 2 * s0 - v = t0 + vc by linarith, show 2 * si - vc = ti + v by linarith, ← hsum]
  have hnonneg : 0 ≤ (vc / (v + vc)) *
      (v * (1 / t0 + 1 / ti - W0 * (1 / vc + 1 / t0)) - Wi * (1 + v / ti)) :=
    mul_nonneg (div_nonneg hvc.le (by linarith)) (by linarith)
  linarith [key2, hnonneg]

/-- **Clipped-corner check** (`contacts.md` §4 lines 202–203):
if `x_i ≥ cut` and `(1 - W_i) * cut * (2 s_i - cut) ≥ e t_i` (with `cut ≤ s_i`),
then `∑ (1 - W_a) F_a(x_a) ≥ 1`. -/
theorem sr_hinge_clipped (s t W : Fin 3 → ℝ) (e cut : ℝ) (i : Fin 3)
    (he : 0 < e) (hs0 : ∀ a, 0 ≤ s a) (ht : ∀ a, 0 < t a) (hW : ∀ a, W a ≤ 1)
    (hcut0 : 0 ≤ cut) (hcuts : cut ≤ s i)
    (x : Fin 3 → ℝ) (hx0 : ∀ a, 0 ≤ x a) (hxi : cut ≤ x i)
    (hclip : e * t i ≤ (1 - W i) * cut * (2 * s i - cut)) :
    1 ≤ ∑ a : Fin 3, (1 - W a) * srF (s a) e (t a) (x a) := by
  have hFi : 1 ≤ (1 - W i) * srF (s i) e (t i) (x i) := by
    have h1 : srF (s i) e (t i) cut ≤ srF (s i) e (t i) (x i) :=
      srF_monoOn he (ht i) hcut0 (hx0 i) hxi
    have h2 : 1 ≤ (1 - W i) * srF (s i) e (t i) cut := by
      rw [srF_eq_of_le hcuts, ← mul_div_assoc, one_le_div (mul_pos he (ht i))]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith [hW i]))
  have hnn : ∀ a : Fin 3, 0 ≤ (1 - W a) * srF (s a) e (t a) (x a) := fun a => by
    have hF0 : srF (s a) e (t a) 0 = 0 := by unfold srF; rw [min_eq_left (hs0 a)]; ring
    have hFa : 0 ≤ srF (s a) e (t a) (x a) :=
      hF0 ▸ srF_monoOn he (ht a) (Set.mem_Ici.mpr le_rfl) (hx0 a) (hx0 a)
    exact mul_nonneg (by linarith [hW a]) hFa
  have hle : (1 - W i) * srF (s i) e (t i) (x i) ≤
      ∑ a : Fin 3, (1 - W a) * srF (s a) e (t a) (x a) :=
    Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ i)
  exact hFi.trans hle

/-- **Loss identity for retained-side algebra** (`contacts.md` §4 line 253):
`tᵢ (2 D'ᵢ + n_k E'ⱼ) = G Nᵢ + Yⱼ + Y_k - Yᵢ - tᵢ nⱼ E'_k`. -/
theorem sr_retained_loss_id (t n D' E' : Fin 3 → ℝ) (e : ℝ)
    (ht0 : t 0 ≠ 0) (ht1 : t 1 ≠ 0) (ht2 : t 2 ≠ 0)
    (k i j : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    let N := srBeta t n
    let Y := srDivLoss t n D' E' e
    let G := e * t 0 * t 1 * t 2
    t i * (2 * D' i + n k * E' j) = G * N i + Y j + Y k - Y i - t i * n j * E' k := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [ne_eq, not_true_eq_false] at hki hkj hij <;>
    (simp only [srBeta, srDivLoss, zbLam, zbSig, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk];
      field_simp; ring)

/-- **Retained-side inequality (6)** (`contacts.md` §4 lines 233–256):
from (B.1) with weights `(1-Wⱼ)/tⱼ, (1-Wᵢ)/tᵢ` and (5) `∑ (1 - W_a) F_a(x_a) ≥ 1`, we get
`G (Wᵢ Nⱼ + Wⱼ Nᵢ) ≤ max (2 - Wᵢ - Wⱼ) (((Wᵢ - W_k) Nⱼ + (Wⱼ - W_k) Nᵢ) / N_k) * Y_k + (Wᵢ - Wⱼ)(Yⱼ - Yᵢ)`. -/
theorem sr_retained_side (s t n D' E' d' W : Fin 3 → ℝ) (e p q : ℝ)
    (k i j : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (he : 0 < e) (ht : ∀ a, 0 < t a) (hN : ∀ a, 0 < srBeta t n a)
    (_hW : ∀ a, W a < 1)
    (hE' : ∀ a, E' a = s a ^ 2 - d' a ^ 2)
    (hd'0 : ∀ a, 0 ≤ d' a) (hd's : ∀ a, d' a ≤ s a)
    (hp0 : 0 ≤ p) (hp : p ≤ d' j) (hq0 : 0 ≤ q) (hq : q ≤ d' i)
    (hlamk : 0 ≤ srDivLoss t n D' E' e k - t i * t j * srBeta t n k * E' k)
    (hB1 : ((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
           ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k) ≤
           ((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2)
    (h5 : 1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
              (1 - W j) * srF (s j) e (t j) (s j - p) +
              (1 - W k) * srF (s k) e (t k) (s k - d' k)) :
    let N := srBeta t n
    let Y := srDivLoss t n D' E' e
    let G := e * t 0 * t 1 * t 2
    G * (W i * N j + W j * N i) ≤
      max (2 - W i - W j) (((W i - W k) * N j + (W j - W k) * N i) / N k) * Y k +
        (W i - W j) * (Y j - Y i) := by
  intro N Y G
  have hti : 0 < t i := ht i
  have htj : 0 < t j := ht j
  have htk : 0 < t k := ht k
  have hNi : 0 < N i := hN i
  have hNj : 0 < N j := hN j
  have hNk : 0 < N k := hN k
  have hnk_eq : n k = t k * (N i + N j) := (srBeta_add_pair t n hij hki.symm hkj.symm htk.ne').symm
  have hni_eq : n i = t i * (N j + N k) := (srBeta_add_pair t n hkj.symm hij.symm hki hti.ne').symm
  have hnj_eq : n j = t j * (N i + N k) := (srBeta_add_pair t n hki.symm hij hkj htj.ne').symm
  have hnk : 0 < n k := by rw [hnk_eq]; positivity
  have hG_eq : G = e * t i * t j * t k := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hki hkj hij <;>
      (simp only [G, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]; try ring)
  have hFi : srF (s i) e (t i) (s i - q) = (s i ^ 2 - q ^ 2) / (e * t i) := by
    rw [srF_eq_of_le (by linarith)]; ring
  have hFj : srF (s j) e (t j) (s j - p) = (s j ^ 2 - p ^ 2) / (e * t j) := by
    rw [srF_eq_of_le (by linarith)]; ring
  have hFk : srF (s k) e (t k) (s k - d' k) = E' k / (e * t k) := by
    rw [srF_eq_of_le (by linarith [hd'0 k]), hE' k]; ring
  rw [hFi, hFj, hFk] at h5
  have h5' : e * t i * t j * n k ≤
      (1 - W i) * t j * (n k * (s i ^ 2 - q ^ 2)) +
      (1 - W j) * t i * (n k * (s j ^ 2 - p ^ 2)) +
      (1 - W k) * n k * t i * t j * E' k / t k := by
    have hmul := mul_le_mul_of_nonneg_left h5 (show 0 ≤ e * t i * t j * n k by positivity)
    calc e * t i * t j * n k = e * t i * t j * n k * 1 := (mul_one _).symm
      _ ≤ _ := hmul
      _ = _ := by field_simp
  have hB1' : (1 - W i) * t j * (n k * (s i ^ 2 - q ^ 2)) +
      (1 - W j) * t i * (n k * (s j ^ 2 - p ^ 2)) ≤
      (1 - W i) * t j * (2 * D' j + n k * E' i) +
      (1 - W j) * t i * (2 * D' i + n k * E' j) := by
    have hmul := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ t i * t j * n k by positivity)
    have hL : t i * t j * n k * (((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
        ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k)) =
        (1 - W j) * t i * (n k * d' j ^ 2 - 2 * D' i) +
        (1 - W i) * t j * (n k * d' i ^ 2 - 2 * D' j) := by field_simp
    have hR : t i * t j * n k * (((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2) =
        (1 - W j) * t i * (n k * p ^ 2) + (1 - W i) * t j * (n k * q ^ 2) := by field_simp
    rw [hL, hR] at hmul
    rw [hE' i, hE' j]
    linarith
  have hcomb : e * t i * t j * n k ≤
      (1 - W i) * (t j * (2 * D' j + n k * E' i)) +
      (1 - W j) * (t i * (2 * D' i + n k * E' j)) +
      (1 - W k) * n k * t i * t j * E' k / t k := by linarith
  have hid_i := sr_retained_loss_id t n D' E' e (ht 0).ne' (ht 1).ne' (ht 2).ne' k i j hki hkj hij
  have hid_j := sr_retained_loss_id t n D' E' e (ht 0).ne' (ht 1).ne' (ht 2).ne' k j i hkj hki hij.symm
  dsimp only [] at hid_i hid_j
  rw [hid_i, hid_j] at hcomb
  set A := 2 - W i - W j
  set B := ((W i - W k) * N j + (W j - W k) * N i) / N k
  set Z := t i * t j * N k * E' k
  have hsimp : G * (W i * N j + W j * N i) ≤
      A * (Y k - Z) + B * Z + (W i - W j) * (Y j - Y i) := by
    have h1 : e * t i * t j * n k = G * (N i + N j) := by rw [hnk_eq, hG_eq]; ring
    have h2 : (1 - W k) * n k * t i * t j * E' k / t k =
        (1 - W k) * (N i + N j) * t i * t j * E' k := by
      rw [hnk_eq]; field_simp
    have h3 : t i * n j * E' k = t i * t j * (N i + N k) * E' k := by rw [hnj_eq]; ring
    have h4 : t j * n i * E' k = t i * t j * (N j + N k) * E' k := by rw [hni_eq]; ring
    have hBZ : B * Z = t i * t j * E' k * ((W i - W k) * N j + (W j - W k) * N i) := by
      simp only [B, Z]; field_simp [hNk.ne']
    rw [h1, h2, h3, h4] at hcomb
    rw [hBZ]
    dsimp only [A, Z]
    have hdiff : (2 - W i - W j) * (Y k - t i * t j * N k * E' k) +
        t i * t j * E' k * ((W i - W k) * N j + (W j - W k) * N i) +
        (W i - W j) * (Y j - Y i) - G * (W i * N j + W j * N i) =
        (1 - W i) * (G * N j + Y i + Y k - Y j - t i * t j * (N j + N k) * E' k) +
        (1 - W j) * (G * N i + Y j + Y k - Y i - t i * t j * (N i + N k) * E' k) +
        (1 - W k) * (N i + N j) * t i * t j * E' k - G * (N i + N j) := by ring
    linarith only [hcomb, hdiff]
  have hZ0 : 0 ≤ Z := by
    have hEk0 : 0 ≤ E' k := by rw [hE' k]; nlinarith only [hd'0 k, hd's k]
    positivity
  have hZY : 0 ≤ Y k - Z := by linarith only [hlamk]
  have hmax : A * (Y k - Z) + B * Z ≤ max A B * Y k := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left A B) hZY
    have h2 := mul_le_mul_of_nonneg_right (le_max_right A B) hZ0
    linarith only [h1, h2]
  linarith only [hsimp, hmax]

/-- **Farkas contradiction** (`contacts.md` §4 lines 258–266):
if `Y ≥ 0`, `M Y ≥ b`, `B · Y ≤ C'`, `0 ≤ C'`, and there exists `d ≥ 0` with `dᵀ b > 0` and
`(dᵀ b) Bᵢ > C' (dᵀ M)ᵢ` for all `i`, then `False`. -/
theorem sr_farkas_contradiction
    (M : Fin 3 → Fin 3 → ℝ) (b B Y d : Fin 3 → ℝ) (C' : ℝ)
    (hC' : 0 ≤ C')
    (hY0 : ∀ i, 0 ≤ Y i)
    (hMY : ∀ k, b k ≤ ∑ i, M k i * Y i)
    (hBY : ∑ i, B i * Y i ≤ C')
    (hd0 : ∀ k, 0 ≤ d k)
    (hdb : 0 < ∑ k, d k * b k)
    (hsep : ∀ i, C' * (∑ k, d k * M k i) < (∑ k, d k * b k) * B i) :
    False := by
  set z := ∑ k, d k * b k
  have h1 : z ≤ ∑ i, (∑ k, d k * M k i) * Y i := by
    calc z = ∑ k, d k * b k := rfl
      _ ≤ ∑ k, d k * (∑ i, M k i * Y i) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hMY k) (hd0 k)
      _ = ∑ i, (∑ k, d k * M k i) * Y i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hYne : ∃ i, 0 < Y i := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i, Y i = 0 := fun i => le_antisymm (hall i) (hY0 i)
    simp [h0] at h1
    linarith
  have hstrict : C' * (∑ i, (∑ k, d k * M k i) * Y i) < z * (∑ i, B i * Y i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      have := mul_le_mul_of_nonneg_right (hsep i).le (hY0 i)
      linarith
    · obtain ⟨i0, hi0⟩ := hYne
      refine ⟨i0, Finset.mem_univ _, ?_⟩
      have := mul_lt_mul_of_pos_right (hsep i0) hi0
      linarith
  have h2 : C' * z ≤ C' * (∑ i, (∑ k, d k * M k i) * Y i) := mul_le_mul_of_nonneg_left h1 hC'
  have h3 : z * (∑ i, B i * Y i) ≤ z * C' := mul_le_mul_of_nonneg_left hBY hdb.le
  linarith

end CornerTest

end Modular
end APSPResearch
