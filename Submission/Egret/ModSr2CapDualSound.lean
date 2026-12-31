/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapDualSound of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapMove
import Submission.Egret.ModSr2CapSound6
set_option maxHeartbeats 1800000

/-!
# the cap checker bridge: interval soundness of the `planes` / `valid` (ModSr2CapDualSound)

`sr2DS_valid_sound`: if `planes nI WI = some M` and `valid wI M cap v₀ v₁ v₂ = true`, then for
every real `W ∈ WI`, `N ∈ nI` (with `N > 0`), `w ≥ wI.lo`, `T* ≤ cap.hi` the multiplier
`u = v/unitZ` is nonnegative, satisfies `uᵀM(N) ≤ w` columnwise (`sr2M`) and
`T* < uᵀb(N)` (`sr2b`). These are exactly the hypotheses of `sr2Dual_direct` /
`sr2Dual_inter` (cap.md §6).
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2DualSound

/-- A real triple in a `V3` of intervals. -/
def sr2DSmem (I : V3) (x : Fin 3 → ℝ) : Prop := I.i0.mem (x 0) ∧ I.i1.mem (x 1) ∧ I.i2.mem (x 2)

private theorem sr2DS_T : (0 : ℝ) < (srTick : ℝ) := srTick_real_pos

theorem sr2DS_mem_isub {n : ℤ} {I : SrIval} {x : ℝ} (h : I.mem x) :
    (isub n I).mem ((n : ℝ) - x) := by
  obtain ⟨h1, h2⟩ := h
  simp only [isub, mem]; push_cast
  constructor <;> nlinarith

/-- One row of `planes`: upper bounds on the entries, lower bound on the right side. -/
theorem sr2DS_planeRow {Wk Wi Wj nk ni nj : SrIval} {wk wi wj xk xi xj : ℝ}
    (hWk : Wk.mem wk) (hWi : Wi.mem wi) (hWj : Wj.mem wj) (hnk : nk.mem xk) (hni : ni.mem xi)
    (hnj : nj.mem xj) {r : ℤ × ℤ × ℤ × ℤ} (h : planeRow Wk Wi Wj nk ni nj = some r) :
    max (2 - wi - wj) (((wi - wk) * xj + (wj - wk) * xi) / xk) * (srTick : ℝ) ≤ (r.1 : ℝ) ∧
    (wj - wi) * (srTick : ℝ) ≤ (r.2.1 : ℝ) ∧ (wi - wj) * (srTick : ℝ) ≤ (r.2.2.1 : ℝ) ∧
    (r.2.2.2 : ℝ) ≤ (wi * xj + wj * xi) * (srTick : ℝ) := by
  unfold planeRow at h
  set x := add (mul (sub Wi Wk) nj) (mul (sub Wj Wk) ni)
  have hx : x.mem ((wi - wk) * xj + (wj - wk) * xi) :=
    mem_add (mem_mul (mem_sub hWi hWk) hnj) (mem_mul (mem_sub hWj hWk) hni)
  cases hd : div x nk with
  | none => simp [hd] at h
  | some K =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
    have h' := Option.some.inj h
    subst h'
    obtain ⟨-, hK⟩ := mem_div hx hnk hd
    have h2 : (sub (isub 2 Wi) Wj).mem (2 - wi - wj) := by
      have := mem_sub (sr2DS_mem_isub (n := 2) hWi) hWj; push_cast at this; exact this
    refine ⟨?_, (mem_sub hWj hWi).2, (mem_sub hWi hWj).2,
      (mem_add (mem_mul hWi hnj) (mem_mul hWj hni)).1⟩
    simp only
    push_cast
    rw [max_mul_of_nonneg _ _ sr2DS_T.le]
    exact max_le_max h2.2 hK.2

/-- Column step of `valid`. -/
theorem sr2DS_col {U T v0 v1 v2 e0 e1 e2 m0 m1 m2 L wc : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (h0 : e0 * T ≤ m0) (h1 : e1 * T ≤ m1)
    (h2 : e2 * T ≤ m2) (hc : v0 * m0 + v1 * m1 + v2 * m2 ≤ U * L) (hL : L ≤ wc * T) :
    ∑ r : Fin 3, ![v0 / U, v1 / U, v2 / U] r * ![e0, e1, e2] r ≤ wc := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← mul_le_mul_iff_of_pos_right (mul_pos hU hT)]
  have e : (v0 / U * e0 + v1 / U * e1 + v2 / U * e2) * (U * T) =
      v0 * (e0 * T) + v1 * (e1 * T) + v2 * (e2 * T) := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h0 hv0, mul_le_mul_of_nonneg_left h1 hv1,
    mul_le_mul_of_nonneg_left h2 hv2, mul_le_mul_of_nonneg_left hL hU.le]

/-- Right-side step of `valid`. -/
theorem sr2DS_rhs {U T v0 v1 v2 e0 e1 e2 m0 m1 m2 capHi Ts : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (h0 : m0 ≤ e0 * T) (h1 : m1 ≤ e1 * T)
    (h2 : m2 ≤ e2 * T) (hc : U * capHi < v0 * m0 + v1 * m1 + v2 * m2) (hTs : Ts * T ≤ capHi) :
    Ts < ∑ r : Fin 3, ![v0 / U, v1 / U, v2 / U] r * ![e0, e1, e2] r := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← mul_lt_mul_iff_of_pos_right (mul_pos hU hT)]
  have e : (v0 / U * e0 + v1 / U * e1 + v2 / U * e2) * (U * T) =
      v0 * (e0 * T) + v1 * (e1 * T) + v2 * (e2 * T) := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h0 hv0, mul_le_mul_of_nonneg_left h1 hv1,
    mul_le_mul_of_nonneg_left h2 hv2, mul_le_mul_of_nonneg_left hTs hU.le]

set_option maxHeartbeats 3200000 in
/-- **Soundness of `planes` + `valid`.** -/
theorem sr2DS_valid_sound {nI WI wI : V3} {M : Rows} {cap : SrIval} {v0 v1 v2 : ℤ}
    {N W w : Fin 3 → ℝ} {Ts : ℝ}
    (hN : sr2DSmem nI N) (hW : sr2DSmem WI W)
    (hw : (wI.i0.lo : ℝ) ≤ w 0 * srTick ∧ (wI.i1.lo : ℝ) ≤ w 1 * srTick ∧
      (wI.i2.lo : ℝ) ≤ w 2 * srTick)
    (hTs : Ts * srTick ≤ (cap.hi : ℝ))
    (hM : planes nI WI = some M) (hv : valid wI M cap v0 v1 v2 = true) :
    let u : Fin 3 → ℝ := ![(v0 : ℝ) / unitZ, (v1 : ℝ) / unitZ, (v2 : ℝ) / unitZ]
    (∀ r, 0 ≤ u r) ∧ (∀ c, ∑ r, u r * sr2M W N r c ≤ w c) ∧ Ts < ∑ r, u r * sr2b W N r := by
  intro u
  obtain ⟨hN0, hN1, hN2⟩ := hN
  obtain ⟨hW0, hW1, hW2⟩ := hW
  unfold planes at hM
  cases h0 : planeRow WI.i0 WI.i1 WI.i2 nI.i0 nI.i1 nI.i2 with
  | none => simp [h0] at hM
  | some ra =>
  cases h1 : planeRow WI.i1 WI.i2 WI.i0 nI.i1 nI.i2 nI.i0 with
  | none => simp [h0, h1] at hM
  | some rb =>
  cases h2 : planeRow WI.i2 WI.i0 WI.i1 nI.i2 nI.i0 nI.i1 with
  | none => simp [h0, h1, h2] at hM
  | some rc =>
  simp only [h0, h1, h2, Option.bind_eq_bind, Option.bind_some] at hM
  have hM' := Option.some.inj hM
  subst hM'
  obtain ⟨a0, a1, a2, ar⟩ := sr2DS_planeRow hW0 hW1 hW2 hN0 hN1 hN2 h0
  obtain ⟨b1, b2, b0, br⟩ := sr2DS_planeRow hW1 hW2 hW0 hN1 hN2 hN0 h1
  obtain ⟨c2, c0, c1, cr⟩ := sr2DS_planeRow hW2 hW0 hW1 hN2 hN0 hN1 h2
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hc0⟩, hc1⟩, hc2⟩, hcap⟩ := hv
  have hU : (0 : ℝ) < unitZ := by norm_num [unitZ]
  have hT := sr2DS_T
  have hv0' : (0 : ℝ) ≤ v0 := by exact_mod_cast hv0
  have hv1' : (0 : ℝ) ≤ v1 := by exact_mod_cast hv1
  have hv2' : (0 : ℝ) ≤ v2 := by exact_mod_cast hv2
  have hc0' : (v0 : ℝ) * ra.1 + v1 * rb.2.2.1 + v2 * rc.2.1 ≤ unitZ * wI.i0.lo := by
    exact_mod_cast hc0
  have hc1' : (v0 : ℝ) * ra.2.1 + v1 * rb.1 + v2 * rc.2.2.1 ≤ unitZ * wI.i1.lo := by
    exact_mod_cast hc1
  have hc2' : (v0 : ℝ) * ra.2.2.1 + v1 * rb.2.1 + v2 * rc.1 ≤ unitZ * wI.i2.lo := by
    exact_mod_cast hc2
  have hcap' : (unitZ : ℝ) * cap.hi < v0 * ra.2.2.2 + v1 * rb.2.2.2 + v2 * rc.2.2.2 := by
    exact_mod_cast hcap
  obtain ⟨hw0, hw1, hw2⟩ := hw
  refine ⟨fun r => by fin_cases r <;> simp [u] <;> positivity, fun c => ?_, ?_⟩
  · fin_cases c
    · exact sr2DS_col hU hT hv0' hv1' hv2' (by simpa [sr2M] using a0) (by simpa [sr2M] using b0)
        (by simpa [sr2M] using c0) hc0' hw0
    · exact sr2DS_col hU hT hv0' hv1' hv2' (by simpa [sr2M] using a1) (by simpa [sr2M] using b1)
        (by simpa [sr2M] using c1) hc1' hw1
    · exact sr2DS_col hU hT hv0' hv1' hv2' (by simpa [sr2M] using a2) (by simpa [sr2M] using b2)
        (by simpa [sr2M] using c2) hc2' hw2
  · exact sr2DS_rhs hU hT hv0' hv1' hv2' (by simpa [sr2b] using ar) (by simpa [sr2b] using br)
      (by simpa [sr2b] using cr) hcap' hTs

end Sr2DualSound

end Modular
end APSPResearch
