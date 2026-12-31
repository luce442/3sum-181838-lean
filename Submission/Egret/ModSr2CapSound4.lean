/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound4 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGeom2
set_option maxHeartbeats 1800000

/-!
# the cap checker §4–§5 (first half): the cubic angular estimate (5) and the plane (6) (ModSr2CapSound4)

Reference: `cap.md` §4 (estimate (5)) and §5 up to (6).

* `sr2Ang_arcsin_ge`: `x + x³/6 ≤ arcsin x` on `[0, 1]`.
* `sr2Ang_bounds` (**(5)**, with `I_+ = I`, i.e. no `sum_clip`): for a contact with lengths
  `l₀, l₁, l₂`, offset `z`, `S` the original `s₁`, `m_* ≤ l₀, l₂`, `S < 2 m_*`,
  `I = √(1 − S²/(4m_*²))`, `u = |y|/l₁`, `y = l₀ − l₂` and any `0 ≤ F₀ ≤ (z/S)²`:
  `sign φ = sign y`, `z·(2I/π)(1 + F₀/6)(u + (I²/6)u³) ≤ |φ|` and `|φ| ≤ z u / I`.
* `sr2Pl_case` (§5, the two threshold cases): with `F(u) = U u` (`u ≤ 0`), `u + α u³` (`u ≥ 0`)
  and `0 < c ≤ z b`, either `Y ≥ c (F(−y/q) − d₀)` (plus case, `ζ ≥ −z b d₀`) or
  `Y ≥ c (F(y/q) + d₀)` (minus case).
* `sr2Pl_plane` (**(6)**): from `Y ≥ 0`, `Y ≥ c (F(u) − d)` and a tangent point `h ≥ 0` with
  `A ≤ 1 + 3αh²`, `B ≥ 2αh³`, `D ≥ (d+B)/A`, `D ≥ d/U`, `0 < C ≤ cA` we get `Y ≥ C (u − D)`.
-/

namespace APSPResearch
namespace Modular

open Classical MeasureTheory Set Filter Topology

section Sr2Angular

/-- `θ − sin θ − sin³ θ / 6` is monotone on `[0, π/2]`. -/
private theorem sr2Ang_aux_mono :
    MonotoneOn (fun θ : ℝ => θ - Real.sin θ - Real.sin θ ^ 3 / 6) (Set.Icc 0 (Real.pi / 2)) := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => θ - Real.sin θ - Real.sin θ ^ 3 / 6)
      (1 - Real.cos θ - (3 * Real.sin θ ^ 2 * Real.cos θ) / 6) θ := by
    intro θ
    have h1 : HasDerivAt (fun x => Real.sin x ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have := (Real.hasDerivAt_sin θ).fun_pow 3
      simpa using this
    have := ((hasDerivAt_id' θ).sub (Real.hasDerivAt_sin θ)).sub (h1.div_const 6)
    exact this
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (Continuous.continuousOn (by fun_prop))
  · intro θ _; exact (hd θ).differentiableAt.differentiableWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by rw [Real.sin_sq]
    rw [hs]
    nlinarith [mul_nonneg (sq_nonneg (1 - Real.cos θ)) (by linarith : (0 : ℝ) ≤ Real.cos θ + 2)]

/-- `x + x³/6 ≤ arcsin x` for `0 ≤ x ≤ 1`. -/
theorem sr2Ang_arcsin_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + x ^ 3 / 6 ≤ Real.arcsin x := by
  have hθ0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0
  have hθ1 : Real.arcsin x ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
  have h := sr2Ang_aux_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hθ0, hθ1⟩ hθ0
  simp only [Real.sin_zero] at h
  rw [Real.sin_arcsin (by linarith) hx1] at h
  linarith

/-- `1/√(1−w) ≥ 1 + w/2` in the multiplied form used below. -/
private theorem sr2Ang_J_le (l1 J w : ℝ) (hl1 : 0 < l1) (hJ : 0 ≤ J) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hJ2 : J ^ 2 = l1 ^ 2 * (1 - w)) : J * (1 + w / 2) ≤ l1 := by
  have h1 : (J * (1 + w / 2)) ^ 2 ≤ l1 ^ 2 := by
    rw [mul_pow, hJ2]
    have : (1 - w) * (1 + w / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg w, mul_nonneg hw0 (sq_nonneg w)]
    nlinarith [sq_nonneg l1]
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h hl1.le two_ne_zero
  linarith

/-- Algebra for the cubic term: with `g = a(1+w)`, `2a(1+a²/6)(1+w) ≤ 2(g + g³/6)`. -/
private theorem sr2Ang_cubic_alg (a w : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    2 * (a * (1 + a ^ 2 / 6)) * (1 + w) ≤ 2 * (a * (1 + w) + (a * (1 + w)) ^ 3 / 6) := by
  have h1 : (1 + w) ≤ (1 + w) ^ 3 := by nlinarith [mul_nonneg hw (sq_nonneg w), sq_nonneg w]
  have h2 : a ^ 3 * (1 + w) ≤ a ^ 3 * (1 + w) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [h2]

set_option maxHeartbeats 1600000 in
/-- Pointwise cubic lower bound on the angle difference at a height `t ∈ (0,1)`, for any
`0 < I` below the half-angle root (generic in how that root is bounded). -/
private theorem sr2Ang_pointwiseG
    (l0 l1 l2 z S F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hl0h : S ≤ 2 * l0) (hl2h : S ≤ 2 * l2)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht1 : |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    (ht2' : Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI : 0 < I) (hu_def : u = |l0 - l2| / l1)
    (hrad_ge : I ≤ Real.sqrt (1 - (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
      (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) ^ 2) /
      (4 * Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) * Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)))) :
    (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  set lb := 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) with hlb_def
  set y := l0 - l2
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hl0 : 0 < l0 := by linarith
  have hl2 : 0 < l2 := by linarith
  set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hz, hzl1]) ht2_nn
  have hzS2 : t ^ 2 * z ^ 2 < S ^ 2 := by
    have h1 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz.le (hzl1.trans hl1S) 2
    have h2 : t ^ 2 * z ^ 2 < 1 * z ^ 2 := mul_lt_mul_of_pos_right ht2 (by positivity)
    linarith
  have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
    have : S ^ 2 ≤ (2 * l0) ^ 2 := pow_le_pow_left₀ hS.le hl0h 2
    nlinarith
  have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
    have : S ^ 2 ≤ (2 * l2) ^ 2 := pow_le_pow_left₀ hS.le hl2h 2
    nlinarith
  have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
    have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by nlinarith [sq_pos_of_pos hl1]
    linarith
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  have hJ : 0 < Jt := Real.sqrt_pos.mpr hJ2
  have hsign := sr_angle_sign At Bt Jt hA hB hJ ht1 ht2'
  have hA_le_l0 : At ≤ l0 := Real.sqrt_le_iff.mpr ⟨hl0.le, by nlinarith⟩
  have hB_le_l2 : Bt ≤ l2 := Real.sqrt_le_iff.mpr ⟨hl2.le, by nlinarith⟩
  have hAB_id : (At - Bt) * (At + Bt) = y * (l0 + l2) := by
    have : At ^ 2 - Bt ^ 2 = l0 ^ 2 - l2 ^ 2 := by
      rw [Real.sq_sqrt hA2.le, Real.sq_sqrt hB2.le]; ring
    nlinarith
  have hAB_ge : |y| ≤ |At - Bt| := by
    have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
      have := congrArg abs hAB_id
      rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
    nlinarith [abs_nonneg (At - Bt)]
  have hhalf := sr_half_angle_sin At Bt Jt hA hB hJ ht1 ht2'
  -- `Jt (1 + F0 t²/2) ≤ l1`
  set w := t ^ 2 * z ^ 2 / l1 ^ 2
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hl1]
  have hJw : Jt ^ 2 = l1 ^ 2 * (1 - w) := by
    rw [Real.sq_sqrt hJ2.le]; simp only [w]; field_simp
  have hJle := sr2Ang_J_le l1 Jt w hl1 hJ.le hw0 hw1 hJw
  have hFw : F0 * t ^ 2 ≤ w := by
    simp only [w]; rw [le_div_iff₀ (by positivity)]
    have h1 : F0 * l1 ^ 2 ≤ F0 * S ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl1.le hl1S 2) hF0
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hF0z) ht2_nn
    linarith only [h2]
  have hJle' : Jt * (1 + F0 * t ^ 2 / 2) ≤ l1 := by
    have : Jt * (1 + F0 * t ^ 2 / 2) ≤ Jt * (1 + w / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFw]) hJ.le
    linarith only [this, hJle]
  -- the sine lower bound `g ≤ sin(|f|/2)`
  set g := I * u * (1 + F0 * t ^ 2 / 2)
  have hu0 : 0 ≤ u := by rw [hu_def]; positivity
  have hg0 : 0 ≤ g := by positivity
  set sv := Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2)
  have hsv_ge : g ≤ sv := by
    have h1 : u * (1 + F0 * t ^ 2 / 2) ≤ |At - Bt| / Jt := by
      rw [le_div_iff₀ hJ]
      have h3 := mul_le_mul_of_nonneg_left hJle' hu0
      have hu : u * l1 = |y| := by rw [hu_def]; field_simp
      calc u * (1 + F0 * t ^ 2 / 2) * Jt = u * (Jt * (1 + F0 * t ^ 2 / 2)) := by ring
        _ ≤ u * l1 := h3
        _ = |y| := hu
        _ ≤ |At - Bt| := hAB_ge
    have h2 : g ≤ (|At - Bt| / Jt) * I := by
      show I * u * (1 + F0 * t ^ 2 / 2) ≤ _
      calc I * u * (1 + F0 * t ^ 2 / 2) = (u * (1 + F0 * t ^ 2 / 2)) * I := by ring
        _ ≤ (|At - Bt| / Jt) * I := mul_le_mul_of_nonneg_right h1 hI.le
    calc g ≤ (|At - Bt| / Jt) * I := h2
      _ ≤ (|At - Bt| / Jt) * Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) :=
          mul_le_mul_of_nonneg_left hrad_ge (by positivity)
      _ = sv := hhalf.symm
  have hsv1 : sv ≤ 1 := Real.sin_le_one _
  have hf_le_pi : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤ Real.pi / 2 := by
    have h0 := srAngle_mem_Icc At Bt Jt
    have h2 := srAngle_mem_Icc Bt At Jt
    have : |srAngle At Bt Jt - srAngle Bt At Jt| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
    linarith only [this]
  have hasin : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 = Real.arcsin sv :=
    (Real.arcsin_sin (by linarith [abs_nonneg (srAngle At Bt Jt - srAngle Bt At Jt), Real.pi_pos])
      hf_le_pi).symm
  have hcub : g + g ^ 3 / 6 ≤ |srAngle At Bt Jt - srAngle Bt At Jt| / 2 := by
    rw [hasin]
    exact (sr2Ang_arcsin_ge hg0 (hsv_ge.trans hsv1)).trans
      (Real.arcsin_le_arcsin hsv_ge)
  have hlb_abs : lb ≤ |srAngle At Bt Jt - srAngle Bt At Jt| := by
    have h := sr2Ang_cubic_alg (I * u) (F0 * t ^ 2 / 2) (by positivity) (by positivity)
    have e1 : lb = 2 * (I * u * (1 + (I * u) ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) := by
      rw [hlb_def]; ring
    have e2 : g = I * u * (1 + F0 * t ^ 2 / 2) := rfl
    rw [e1]; rw [e2] at hcub; linarith
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hBA : Bt ≤ At := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
    have := hsign.2 hBA
    rw [← abs_of_nonneg (by linarith : 0 ≤ srAngle At Bt Jt - srAngle Bt At Jt)]; exact hlb_abs
  · have hAB : At ≤ Bt := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
    have := hsign.1 hAB
    rw [← abs_of_nonpos (by linarith : srAngle At Bt Jt - srAngle Bt At Jt ≤ 0)]; exact hlb_abs

set_option maxHeartbeats 1600000 in
/-- Pointwise cubic lower bound on the angle difference at a height `t ∈ (0,1)` (`I` from `m_*`). -/
private theorem sr2Ang_pointwise
    (l0 l1 l2 z S m_ F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht1 : |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    (ht2' : Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))) (hu_def : u = |l0 - l2| / l1) :
    (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hm : 0 < m_ := by linarith
  have hl0 : 0 < l0 := lt_of_lt_of_le hm hm0
  have hl2 : 0 < l2 := lt_of_lt_of_le hm hm2
  have hI2 : 0 < 1 - S ^ 2 / (4 * m_ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hI : 0 < I := hI_def ▸ Real.sqrt_pos.mpr hI2
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hz, hzl1]) ht2_nn
  have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm0, hSm, hzl1, hl1S, hzt]
  have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm2, hSm, hzl1, hl1S, hzt]
  have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
    have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by nlinarith [sq_pos_of_pos hl1]
    linarith
  refine sr2Ang_pointwiseG l0 l1 l2 z S F0 hz hzl1 hl1S (by linarith) (by linarith) hF0 hF0z t ht
    ht1 ht2' I u hI hu_def ?_
  set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  show I ≤ Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt))
  rw [hI_def]
  have h4AB : 4 * m_ ^ 2 - t ^ 2 * z ^ 2 ≤ 4 * At * Bt := by
    have h1 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
    have h2 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
    have h3 : 0 < m_ ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hSm, hzl1, hl1S, ht2]
    have h4 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ At := Real.sqrt_le_sqrt h1
    have h5 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ Bt := Real.sqrt_le_sqrt h2
    have h6 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ At * Bt := by
      calc m_ ^ 2 - t ^ 2 * z ^ 2 / 4
          = Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) * Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) :=
            (Real.mul_self_sqrt h3.le).symm
        _ ≤ At * Bt := mul_le_mul h4 h5 (Real.sqrt_nonneg _) hA.le
    linarith
  have hJt2 : Jt ^ 2 ≤ S ^ 2 - t ^ 2 * z ^ 2 := by rw [Real.sq_sqrt hJ2.le]; nlinarith
  have hquot : Jt ^ 2 / (4 * At * Bt) ≤ S ^ 2 / (4 * m_ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hgap : 0 ≤ (4 * m_ ^ 2 - S ^ 2) * (t ^ 2 * z ^ 2) :=
      mul_nonneg (by nlinarith [hSm, hS, hm]) (mul_nonneg ht2_nn (sq_nonneg z))
    have hstep : (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) ≤ S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) := by
      linarith
    have h1 : Jt ^ 2 * (4 * m_ ^ 2) ≤ (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) :=
      mul_le_mul_of_nonneg_right hJt2 (by positivity)
    have h2 : S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) ≤ S ^ 2 * (4 * At * Bt) :=
      mul_le_mul_of_nonneg_left h4AB (sq_nonneg S)
    linarith only [h1, hstep, h2]
  have hsub : 1 - S ^ 2 / (4 * m_ ^ 2) ≤ 1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) := by
    have : (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) ≤ Jt ^ 2 / (4 * At * Bt) :=
      div_le_div_of_nonneg_right (by linarith only [sq_nonneg (At - Bt)]) (by positivity)
    linarith only [hquot, this]
  exact Real.sqrt_le_sqrt hsub

set_option maxHeartbeats 1600000 in
/-- Pointwise cubic lower bound with the long-side sum (`sum_clip`, cap.md §4): `I = √(1 − S²/Σ²)`
for any `S < Σ ≤ l₀ + l₂`, with both `l₀, l₂ ≥ S/2`. -/
private theorem sr2Ang_pointwiseS
    (l0 l1 l2 z S Sg F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hl0h : S ≤ 2 * l0) (hl2h : S ≤ 2 * l2) (hSg : S < Sg) (hSgl : Sg ≤ l0 + l2)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht1 : |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    (ht2' : Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / Sg ^ 2)) (hu_def : u = |l0 - l2| / l1) :
    (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hSg0 : 0 < Sg := by linarith
  have hl0 : 0 < l0 := by linarith
  have hl2 : 0 < l2 := by linarith
  have hI2 : 0 < 1 - S ^ 2 / Sg ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hSg hS.le two_ne_zero
  have hI : 0 < I := hI_def ▸ Real.sqrt_pos.mpr hI2
  refine sr2Ang_pointwiseG l0 l1 l2 z S F0 hz hzl1 hl1S hl0h hl2h hF0 hF0z t ht
    ht1 ht2' I u hI hu_def ?_
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  set w := t ^ 2 * z ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hzS2 : w < S ^ 2 := by
    have h1 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz.le (hzl1.trans hl1S) 2
    have h2 : t ^ 2 * z ^ 2 < 1 * z ^ 2 := mul_lt_mul_of_pos_right ht2 (by positivity)
    linarith
  have hS4 : S ^ 2 ≤ 4 * l0 ^ 2 := by nlinarith
  have hS4' : S ^ 2 ≤ 4 * l2 ^ 2 := by nlinarith
  have hA2 : 0 < l0 ^ 2 - w / 4 := by nlinarith
  have hB2 : 0 < l2 ^ 2 - w / 4 := by nlinarith
  have hJ2 : 0 ≤ l1 ^ 2 - w := by
    have : t ^ 2 * l1 ^ 2 ≤ l1 ^ 2 := by nlinarith [sq_nonneg l1]
    have : w ≤ t ^ 2 * l1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzl1 2) ht2_nn
    linarith
  set At := Real.sqrt (l0 ^ 2 - w / 4) with hAt
  set Bt := Real.sqrt (l2 ^ 2 - w / 4) with hBt
  set Jt := Real.sqrt (l1 ^ 2 - w) with hJt
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  have hA' : At ^ 2 = l0 ^ 2 - w / 4 := Real.sq_sqrt hA2.le
  have hB' : Bt ^ 2 = l2 ^ 2 - w / 4 := Real.sq_sqrt hB2.le
  have hJ' : Jt ^ 2 = l1 ^ 2 - w := Real.sq_sqrt hJ2
  -- `ρ = 1 − w/S²`: `A² ≥ l₀²ρ`, `B² ≥ l₂²ρ`, hence `AB ≥ l₀l₂ρ` and `(A+B)² ≥ ρ(l₀+l₂)² ≥ ρΣ²`
  set ρ := 1 - w / S ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by positivity)]; exact hzS2.le
  have hρS : ρ * S ^ 2 = S ^ 2 - w := by rw [hρ]; field_simp
  have hAρ : l0 ^ 2 * ρ ≤ At ^ 2 := by
    rw [hA']
    have : l0 ^ 2 * ρ * S ^ 2 ≤ (l0 ^ 2 - w / 4) * S ^ 2 := by
      have e : l0 ^ 2 * ρ * S ^ 2 = l0 ^ 2 * (S ^ 2 - w) := by rw [mul_assoc, hρS]
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hBρ : l2 ^ 2 * ρ ≤ Bt ^ 2 := by
    rw [hB']
    have : l2 ^ 2 * ρ * S ^ 2 ≤ (l2 ^ 2 - w / 4) * S ^ 2 := by
      have e : l2 ^ 2 * ρ * S ^ 2 = l2 ^ 2 * (S ^ 2 - w) := by rw [mul_assoc, hρS]
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hAB : l0 * l2 * ρ ≤ At * Bt := by
    have h1 : (l0 * l2 * ρ) ^ 2 ≤ (At * Bt) ^ 2 := by
      have : (l0 * l2 * ρ) ^ 2 = (l0 ^ 2 * ρ) * (l2 ^ 2 * ρ) := by ring
      rw [this, mul_pow]
      exact mul_le_mul hAρ hBρ (by positivity) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hsum : Sg ^ 2 * ρ ≤ (At + Bt) ^ 2 := by
    have h1 : Sg ^ 2 ≤ (l0 + l2) ^ 2 := pow_le_pow_left₀ hSg0.le hSgl 2
    have h2 : Sg ^ 2 * ρ ≤ (l0 + l2) ^ 2 * ρ := mul_le_mul_of_nonneg_right h1 hρ0
    nlinarith
  -- `J² Σ² ≤ S² (A+B)²`
  have hJS : Jt ^ 2 * Sg ^ 2 ≤ S ^ 2 * (At + Bt) ^ 2 := by
    have h1 : Jt ^ 2 ≤ S ^ 2 - w := by
      rw [hJ']; have := pow_le_pow_left₀ hl1.le hl1S 2; linarith
    have h2 : Jt ^ 2 * Sg ^ 2 ≤ (S ^ 2 - w) * Sg ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : (S ^ 2 - w) * Sg ^ 2 = S ^ 2 * (Sg ^ 2 * ρ) := by rw [← hρS]; ring
    have h4 : S ^ 2 * (Sg ^ 2 * ρ) ≤ S ^ 2 * (At + Bt) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    linarith
  -- `(J² − (A−B)²)/(4AB) ≤ J²/(A+B)² ≤ S²/Σ²`
  have hJAB : Jt ^ 2 ≤ (At + Bt) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht2' 2
  have hP : 0 < (At + Bt) ^ 2 := by positivity
  have hq1 : (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) ≤ Jt ^ 2 / (At + Bt) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hP]
    have e : 4 * At * Bt = (At + Bt) ^ 2 - (At - Bt) ^ 2 := by ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (At - Bt)) (sub_nonneg.mpr hJAB)]
  have hq2 : Jt ^ 2 / (At + Bt) ^ 2 ≤ S ^ 2 / Sg ^ 2 := by
    rw [div_le_div_iff₀ hP (by positivity)]; linarith
  rw [hI_def]
  exact Real.sqrt_le_sqrt (by linarith)

set_option maxHeartbeats 1600000 in
/-- The integral step of (5): a pointwise cubic bound on `(0, 1)` gives
`z · (2I/π)(1 + F₀/6) · (u + (I²/6) u³) ≤ |φ|`. -/
private theorem sr2Ang_lowerG (l0 l1 l2 z F0 I u : ℝ) (hz : 0 < z)
    (hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (0 ≤ l0 - l2 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
          srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
            srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
      (l0 - l2 ≤ 0 → 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) * (1 + F0 * t ^ 2 / 2) ≤
          -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
            srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))))) :
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| := by
  set K := 2 * (I * u * (1 + I ^ 2 * u ^ 2 / 6)) with hK
  set f : ℝ → ℝ := fun t =>
    srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
    srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) with hf
  have hphi : srPhi l0 l1 l2 z = (z / Real.pi) * ∫ t in (0 : ℝ)..1, f t := rfl
  have hmeas_f : Measurable f := by
    have h1 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    have h2 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    exact h1.sub h2
  have hint_f : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (C := Real.pi) (hs := measure_Ioc_lt_top.ne))
      hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have h0 := srAngle_mem_Icc (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    have h2 := srAngle_mem_Icc (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
  have hae_Icc : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hne0.and hne1)] with t ht h01
    exact ⟨lt_of_le_of_ne ht.1 h01.1.symm, lt_of_le_of_ne ht.2 h01.2⟩
  have hint_lb : IntervalIntegrable (fun t : ℝ => K * (1 + F0 * t ^ 2 / 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hlb_val : ∫ t in (0 : ℝ)..1, K * (1 + F0 * t ^ 2 / 2) = K * (1 + F0 / 6) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have e : (fun t : ℝ => 1 + F0 * t ^ 2 / 2) = fun t => 1 + (F0 / 2) * t ^ 2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have htarget : z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) =
      (z / Real.pi) * (K * (1 + F0 / 6)) := by
    rw [hK]; field_simp
  rw [htarget]
  have hzpi : 0 ≤ z / Real.pi := div_nonneg hz.le Real.pi_pos.le
  rcases le_total 0 (l0 - l2) with hy | hy
  · have hmono : ∫ t in (0 : ℝ)..1, K * (1 + F0 * t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..1, f t :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lb hint_f (by
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
    rw [hlb_val] at hmono
    calc (z / Real.pi) * (K * (1 + F0 / 6)) ≤ (z / Real.pi) * ∫ t in (0 : ℝ)..1, f t :=
          mul_le_mul_of_nonneg_left hmono hzpi
      _ = srPhi l0 l1 l2 z := hphi.symm
      _ ≤ |srPhi l0 l1 l2 z| := le_abs_self _
  · have hmono : ∫ t in (0 : ℝ)..1, K * (1 + F0 * t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..1, -f t :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lb hint_f.neg (by
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2 hy)
    rw [hlb_val, intervalIntegral.integral_neg] at hmono
    calc (z / Real.pi) * (K * (1 + F0 / 6)) ≤ (z / Real.pi) * -∫ t in (0 : ℝ)..1, f t :=
          mul_le_mul_of_nonneg_left hmono hzpi
      _ = -srPhi l0 l1 l2 z := by rw [hphi]; ring
      _ ≤ |srPhi l0 l1 l2 z| := neg_le_abs _

/-- **The cubic lower half of (5)** (`cap.md` §4, `I_+ = I`): with `u = |y|/l₁` and
`0 ≤ F₀ ≤ (z/S)²`, `z · (2I/π)(1 + F₀/6) · (u + (I²/6) u³) ≤ |φ|`. -/
theorem sr2Ang_lower
    (l0 l1 l2 z S m_ F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))) (hu_def : u = |l0 - l2| / l1) :
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| :=
  sr2Ang_lowerG l0 l1 l2 z F0 I u hz fun t ht =>
    sr2Ang_pointwise l0 l1 l2 z S m_ F0 hz hzl1 hl1S hm0 hm2 hSm hF0 hF0z t ht
      (htri t ht).1 (htri t ht).2 I u hI_def hu_def

/-- **The cubic lower half of (5) with the long-side sum** (`cap.md` §4, `sum_clip`):
`I₊ = √(1 − S²/Σ²)` for `S < Σ ≤ l₀ + l₂` and `l₀, l₂ ≥ S/2`. -/
theorem sr2Ang_lowerS
    (l0 l1 l2 z S Sg F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hl0h : S ≤ 2 * l0) (hl2h : S ≤ 2 * l2) (hSg : S < Sg) (hSgl : Sg ≤ l0 + l2)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / Sg ^ 2)) (hu_def : u = |l0 - l2| / l1) :
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| :=
  sr2Ang_lowerG l0 l1 l2 z F0 I u hz fun t ht =>
    sr2Ang_pointwiseS l0 l1 l2 z S Sg F0 hz hzl1 hl1S hl0h hl2h hSg hSgl hF0 hF0z t ht
      (htri t ht).1 (htri t ht).2 I u hI_def hu_def

/-- **(5)** in full (`cap.md` §4 with `I_+ = I`): sign, cubic lower bound and the linear upper
bound `|φ| ≤ z u / I`, `u = |y|/l₁`. -/
theorem sr2Ang_bounds
    (l0 l1 l2 z S m_ F0 : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (hF0 : 0 ≤ F0) (hF0z : F0 * S ^ 2 ≤ z ^ 2)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
    (I u : ℝ) (hI_def : I = Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))) (hu_def : u = |l0 - l2| / l1) :
    (0 ≤ l0 - l2 → 0 ≤ srPhi l0 l1 l2 z) ∧ (l0 - l2 ≤ 0 → srPhi l0 l1 l2 z ≤ 0) ∧
    z * (2 * I / Real.pi) * (1 + F0 / 6) * (u + I ^ 2 / 6 * u ^ 3) ≤ |srPhi l0 l1 l2 z| ∧
    |srPhi l0 l1 l2 z| ≤ z * u / I ∧ 0 < I := by
  have hold := sr_angular_relaxation l0 l1 l2 z S m_ hz hzl1 hl1S hm0 hm2 hSm htri
  simp only at hold
  obtain ⟨h1, h2, _, h4⟩ := hold
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hm : 0 < m_ := by linarith
  have hI2 : 0 < 1 - S ^ 2 / (4 * m_ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hI : 0 < I := hI_def ▸ Real.sqrt_pos.mpr hI2
  refine ⟨h1, h2, sr2Ang_lower l0 l1 l2 z S m_ F0 hz hzl1 hl1S hm0 hm2 hSm hF0 hF0z htri I u
    hI_def hu_def, ?_, hI⟩
  rw [← hI_def] at h4
  have e : Real.pi / (2 * I ^ 2) * (2 * z * I / (Real.pi * S)) * |l0 - l2| =
      (l1 / S) * (z * u / I) := by
    rw [hu_def]; field_simp
  rw [e] at h4
  exact le_of_mul_le_mul_left h4 (div_pos hl1 hS)

end Sr2Angular

section Sr2Plane

/-- The piecewise profile `F(u) = U u` (`u ≤ 0`), `u + α u³` (`u ≥ 0`) of `cap.md` §5. -/
noncomputable def sr2PlF (U α u : ℝ) : ℝ := if u ≤ 0 then U * u else u + α * u ^ 3

/-- **The two threshold cases of §5** (normalized units: `Y, φ, ζ, y, q` divided by `s₁`,
`zb = (z/s₁)·b`): plus case `Y ≥ c(F(−y/q) − d₀)`, minus case `Y ≥ c(F(y/q) + d₀)`. -/
theorem sr2Pl_case (Y φ ζ y q zb α U c d0 : ℝ)
    (hY0 : 0 ≤ Y) (hY : |φ - ζ| ≤ Y) (hq : 0 < q) (hzb : 0 < zb) (hc0 : 0 < c) (hc : c ≤ zb)
    (hsP : 0 ≤ y → 0 ≤ φ) (hsN : y ≤ 0 → φ ≤ 0)
    (hlo : zb * (|y| / q + α * (|y| / q) ^ 3) ≤ |φ|) (hhi : |φ| ≤ zb * U * (|y| / q)) :
    (-zb * d0 ≤ ζ → c * (sr2PlF U α (-y / q) - d0) ≤ Y) ∧
    (ζ < -zb * d0 → c * (sr2PlF U α (y / q) + d0) ≤ Y) := by
  have hY1 := (le_abs_self (φ - ζ)).trans hY
  have hY2 := (neg_le_abs (φ - ζ)).trans hY
  constructor
  · intro hζ
    rcases le_or_gt (sr2PlF U α (-y / q) - d0) 0 with hneg | hpos
    · nlinarith
    · suffices h : zb * (sr2PlF U α (-y / q) - d0) ≤ Y by
        nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]
      rcases le_or_gt y 0 with hy | hy
      · have hu : ¬ (-y / q ≤ 0) ∨ -y / q = 0 := by
          by_cases h0 : y = 0
          · right; simp [h0]
          · left; push Not; exact div_pos (by push Not at h0; exact neg_pos.mpr (lt_of_le_of_ne hy h0)) hq
        have hφ := hsN hy
        have habsy : |y| / q = -y / q := by rw [abs_of_nonpos hy, neg_div]
        rw [abs_of_nonpos hφ, habsy] at hlo
        have hF : sr2PlF U α (-y / q) = -y / q + α * (-y / q) ^ 3 := by
          unfold sr2PlF
          rcases hu with hu | hu
          · rw [if_neg hu]
          · rw [hu]; simp
        rw [hF]; nlinarith
      · have hφ := hsP hy.le
        have hu : -y / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
        have habsy : |y| / q = -(-y / q) := by rw [abs_of_pos hy]; ring
        rw [abs_of_nonneg hφ, habsy] at hhi
        unfold sr2PlF; rw [if_pos hu]
        nlinarith
  · intro hζ
    rcases le_or_gt (sr2PlF U α (y / q) + d0) 0 with hneg | hpos
    · nlinarith
    · suffices h : zb * (sr2PlF U α (y / q) + d0) ≤ Y by
        nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]
      rcases le_or_gt 0 y with hy | hy
      · have hφ := hsP hy
        have habsy : |y| / q = y / q := by rw [abs_of_nonneg hy]
        rw [abs_of_nonneg hφ, habsy] at hlo
        have hF : sr2PlF U α (y / q) = y / q + α * (y / q) ^ 3 := by
          unfold sr2PlF
          by_cases hu : y / q ≤ 0
          · have : y / q = 0 := le_antisymm hu (div_nonneg hy hq.le)
            rw [if_pos hu, this]; simp
          · rw [if_neg hu]
        rw [hF]; nlinarith
      · have hφ := hsN hy.le
        have hu : y / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.le hq.le
        have habsy : |y| / q = -(y / q) := by rw [abs_of_neg hy]; ring
        rw [abs_of_nonpos hφ, habsy] at hhi
        unfold sr2PlF; rw [if_pos hu]
        nlinarith

/-- **The plane (6)**: from `Y ≥ 0` and `Y ≥ c(F(u) − d)`, any tangent data
`A ≤ 1 + 3αh²`, `B ≥ 2αh³` (`h ≥ 0`), `D ≥ (d+B)/A`, `D ≥ d/U`, `0 < C ≤ cA` give
`Y ≥ C(u − D)`. -/
theorem sr2Pl_plane (Y u c d U α h A B C D : ℝ)
    (hY0 : 0 ≤ Y) (hYF : c * (sr2PlF U α u - d) ≤ Y) (hc0 : 0 < c) (hU : 0 < U)
    (hα : 0 ≤ α) (hh : 0 ≤ h) (hA0 : 0 < A) (hA : A ≤ 1 + 3 * α * h ^ 2) (hB : 2 * α * h ^ 3 ≤ B)
    (hD1 : (d + B) / A ≤ D) (hD2 : d / U ≤ D) (hC0 : 0 < C) (hC : C ≤ c * A) :
    C * (u - D) ≤ Y := by
  rcases le_or_gt (u - D) 0 with hneg | hpos
  · nlinarith
  · have hdB : d + B ≤ A * D := by rwa [div_le_iff₀ hA0, mul_comm] at hD1
    have hdU : d ≤ U * D := by rwa [div_le_iff₀ hU, mul_comm] at hD2
    have key : A * (u - D) ≤ sr2PlF U α u - d := by
      unfold sr2PlF
      split_ifs with hu
      · -- `D < u ≤ 0`: affine in `u`, holds at both ends
        have h1 : A * (0 - D) ≤ U * 0 - d := by nlinarith [mul_nonneg hα (mul_nonneg hh hh)]
        have h2 : A * (D - D) ≤ U * D - d := by nlinarith
        -- convex combination `u = λ·0 + (1-λ)·D`
        have hD : D < 0 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ u - D),
          mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ -u)]
      · push Not at hu
        have htan : α * u ^ 3 ≥ 3 * α * h ^ 2 * u - 2 * α * h ^ 3 := by
          have : 0 ≤ α * ((u - h) ^ 2 * (u + 2 * h)) :=
            mul_nonneg hα (mul_nonneg (sq_nonneg _) (by linarith))
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hA hu.le]
    have := mul_le_mul_of_nonneg_left key hc0.le
    nlinarith [mul_le_mul_of_nonneg_right hC hpos.le]

end Sr2Plane

end Modular
end APSPResearch
