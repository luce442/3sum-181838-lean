import Submission.MinPlusLocal.Shape
import Submission.Egret.ModSr2CapSound4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- A rational supporting line to the inverse sine at the critical angles.
All decimals here and below denote exact rationals. -/
theorem sine_support {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ Real.pi) :
    1.23*Real.sin x - 0.0947 ≤ x := by
  let y := Real.arccos (100/123)
  have hy : 0 ≤ y := Real.arccos_nonneg _
  have hyπ : y ≤ Real.pi := Real.arccos_le_pi _
  have hc : Real.cos y = 100/123 := Real.cos_arccos (by norm_num) (by norm_num)
  have hyb : 0.62148 ≤ y := by
    let a : ℝ := 0.31074
    have ha : 0 ≤ a := by norm_num [a]
    have hs := (abs_le.mp (Real.sin_bound (by norm_num [a] : |a| ≤ 1))).2
    rw [abs_of_nonneg ha] at hs
    have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi ha (by unfold a; linarith [Real.pi_gt_three])
    have hb : Real.sin a ≤ a-a^3/6+a^5/100 := by linarith
    have hh : 100/123 ≤ Real.cos (2*a) := by
      rw [Real.cos_two_mul']
      have h1 := pow_le_pow_left₀ hs0 hb 2
      have h2 := Real.sin_sq_add_cos_sq a
      unfold a at *
      linarith only [h1,h2]
    by_contra! hx
    have ht : y < 2*a := by unfold a; linarith
    have H := Real.strictAntiOn_cos ⟨hy,hyπ⟩
      ⟨by positivity,by unfold a; linarith [Real.pi_gt_three]⟩ ht
    exact (not_lt_of_ge (hc.le.trans hh)) H
  have hs : 1.23*Real.sin y ≤ 0.71618 := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hy hyπ))
      (by norm_num : (0:ℝ) ≤ 0.71618)).mp
    have ht := Real.sin_sq_add_cos_sq y
    rw [hc] at ht
    linarith only [ht]
  have he : 1.23*(Real.sin x - Real.sin y) ≤ x-y := by
    rcases lt_trichotomy x y with H|H|H
    · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos H
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
      have hm := Real.cos_le_cos_of_nonneg_of_le_pi (h0.trans ht.1.le) hyπ ht.2.le
      rw [hc,he] at hm
      linarith only [(le_div_iff₀ (sub_pos.mpr H)).mp hm]
    · rw [H]; simp
    · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos H
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
      have hm := Real.cos_le_cos_of_nonneg_of_le_pi hy (ht.2.le.trans hπ) ht.1.le
      rw [hc,he] at hm
      linarith only [(div_le_iff₀ (sub_pos.mpr H)).mp hm]
  linarith only [he,hyb,hs]

/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted from ModSr2CapSound4 of josephbebel/3sum-egret-transfer,
   dbba2b556222d784632faf652b020c89a65c78e5. Replaced the cubic
   estimate by a supporting line before integration. -/
open MeasureTheory Set
theorem tanAng_J_le (l1 J w : ℝ) (hl1 : 0 < l1) (hJ : 0 ≤ J) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hJ2 : J ^ 2 = l1 ^ 2 * (1 - w)) : J * (1 + w / 2) ≤ l1 := by
  have h1 : (J * (1 + w / 2)) ^ 2 ≤ l1 ^ 2 := by
    rw [mul_pow, hJ2]
    have : (1 - w) * (1 + w / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg w, mul_nonneg hw0 (sq_nonneg w)]
    nlinarith [sq_nonneg l1]
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h hl1.le two_ne_zero
  linarith

theorem tanAng_pointwiseG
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
    (0 ≤ l0 - l2 → 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 ≤
        -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))) := by
  set lb := 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 with hlb_def
  set y := l0 - l2
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hl0 : 0 < l0 := by linarith
  have hl2 : 0 < l2 := by linarith
  set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
  set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
  have ht2 : t ^ 2 < 1 := by nlinarith only [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzl1 2) ht2_nn
  have hzS2 : t ^ 2 * z ^ 2 < S ^ 2 := by
    have h1 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz.le (hzl1.trans hl1S) 2
    have h2 : t ^ 2 * z ^ 2 < 1 * z ^ 2 := mul_lt_mul_of_pos_right ht2 (by positivity)
    linarith
  have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
    have : S ^ 2 ≤ (2 * l0) ^ 2 := pow_le_pow_left₀ hS.le hl0h 2
    linarith only [this,hzS2]
  have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
    have : S ^ 2 ≤ (2 * l2) ^ 2 := pow_le_pow_left₀ hS.le hl2h 2
    linarith only [this,hzS2]
  have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
    have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by simpa using mul_lt_mul_of_pos_right ht2 (sq_pos_of_pos hl1)
    linarith
  have hA : 0 < At := Real.sqrt_pos.mpr hA2
  have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
  have hJ : 0 < Jt := Real.sqrt_pos.mpr hJ2
  have hsign := sr_angle_sign At Bt Jt hA hB hJ ht1 ht2'
  have hA_le_l0 : At ≤ l0 := Real.sqrt_le_iff.mpr ⟨hl0.le, sub_le_self _ (by positivity)⟩
  have hB_le_l2 : Bt ≤ l2 := Real.sqrt_le_iff.mpr ⟨hl2.le, sub_le_self _ (by positivity)⟩
  have hAB_id : (At - Bt) * (At + Bt) = y * (l0 + l2) := by
    have : At ^ 2 - Bt ^ 2 = l0 ^ 2 - l2 ^ 2 := by
      rw [Real.sq_sqrt hA2.le, Real.sq_sqrt hB2.le]; ring
    unfold y; linarith only [this]
  have hAB_ge : |y| ≤ |At - Bt| := by
    have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
      have := congrArg abs hAB_id
      rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
    apply (mul_le_mul_iff_left₀ (add_pos hl0 hl2)).mp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (add_le_add hA_le_l0 hB_le_l2) (abs_nonneg _)
  have hhalf := sr_half_angle_sin At Bt Jt hA hB hJ ht1 ht2'
  -- `Jt (1 + F0 t²/2) ≤ l1`
  set w := t ^ 2 * z ^ 2 / l1 ^ 2
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by rw [div_lt_one (by positivity)]; linarith only [hJ2]
  have hJw : Jt ^ 2 = l1 ^ 2 * (1 - w) := by
    rw [Real.sq_sqrt hJ2.le]; simp only [w]; field_simp
  have hJle := tanAng_J_le l1 Jt w hl1 hJ.le hw0 hw1 hJw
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

  have hf_le_pi : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤ Real.pi / 2 := by
    have h0 := srAngle_mem_Icc At Bt Jt
    have h2 := srAngle_mem_Icc Bt At Jt
    have : |srAngle At Bt Jt - srAngle Bt At Jt| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
    linarith only [this]
  have hlb_abs : lb ≤ |srAngle At Bt Jt - srAngle Bt At Jt| := by
    have ht := sine_support (by positivity : 0 ≤ |srAngle At Bt Jt - srAngle Bt At Jt| / 2)
      (hf_le_pi.trans (by linarith only [Real.pi_pos]))
    unfold lb
    unfold sv g at hsv_ge
    linarith only [ht,hsv_ge]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hBA : Bt ≤ At := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
    have := hsign.2 hBA
    rw [← abs_of_nonneg (by linarith : 0 ≤ srAngle At Bt Jt - srAngle Bt At Jt)]; exact hlb_abs
  · have hAB : At ≤ Bt := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
    have := hsign.1 hAB
    rw [← abs_of_nonpos (by linarith : srAngle At Bt Jt - srAngle Bt At Jt ≤ 0)]; exact hlb_abs

theorem tanAng_pointwiseS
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
    (0 ≤ l0 - l2 → 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 ≤
        srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
          srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
    (l0 - l2 ≤ 0 → 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 ≤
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
  refine tanAng_pointwiseG l0 l1 l2 z S F0 hz hzl1 hl1S hl0h hl2h hF0 hF0z t ht
    ht1 ht2' I u hI hu_def ?_
  have ht2 : t ^ 2 < 1 := by nlinarith only [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  set w := t ^ 2 * z ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hzS2 : w < S ^ 2 := by
    have h1 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz.le (hzl1.trans hl1S) 2
    have h2 : t ^ 2 * z ^ 2 < 1 * z ^ 2 := mul_lt_mul_of_pos_right ht2 (by positivity)
    linarith
  have hS4 : S ^ 2 ≤ 4 * l0 ^ 2 := by linarith only [pow_le_pow_left₀ hS.le hl0h 2]
  have hS4' : S ^ 2 ≤ 4 * l2 ^ 2 := by linarith only [pow_le_pow_left₀ hS.le hl2h 2]
  have hA2 : 0 < l0 ^ 2 - w / 4 := by linarith only [hS4,hzS2]
  have hB2 : 0 < l2 ^ 2 - w / 4 := by linarith only [hS4',hzS2]
  have hJ2 : 0 ≤ l1 ^ 2 - w := by
    have : t ^ 2 * l1 ^ 2 ≤ l1 ^ 2 := by simpa using mul_le_mul_of_nonneg_right ht2.le (sq_nonneg l1)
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
      rw [e]; linarith only [mul_le_mul_of_nonneg_right hS4 hw0]
    exact le_of_mul_le_mul_right this (by positivity)
  have hBρ : l2 ^ 2 * ρ ≤ Bt ^ 2 := by
    rw [hB']
    have : l2 ^ 2 * ρ * S ^ 2 ≤ (l2 ^ 2 - w / 4) * S ^ 2 := by
      have e : l2 ^ 2 * ρ * S ^ 2 = l2 ^ 2 * (S ^ 2 - w) := by rw [mul_assoc, hρS]
      rw [e]; linarith only [mul_le_mul_of_nonneg_right hS4' hw0]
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
    linarith only [hAρ,hBρ,hAB,h2]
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
    linarith only [mul_nonneg (sq_nonneg (At - Bt)) (sub_nonneg.mpr hJAB)]
  have hq2 : Jt ^ 2 / (At + Bt) ^ 2 ≤ S ^ 2 / Sg ^ 2 := by
    rw [div_le_div_iff₀ hP (by positivity)]; exact hJS
  rw [hI_def]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (hq1.trans hq2) _)

open MeasureTheory Set
theorem tanAng_lowerG (l0 l1 l2 z F0 I u : ℝ) (hz : 0 < z)
    (hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (0 ≤ l0 - l2 → 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 ≤
          srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
            srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) ∧
      (l0 - l2 ≤ 0 → 2 * (1.23 * (I * u)) * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947 ≤
          -(srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
            srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
              (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))))) :
    2 * (z / Real.pi) * (1.23*(I*u)*(1+F0/6) - 0.0947) ≤ |srPhi l0 l1 l2 z| := by
  set K := 2 * (1.23 * (I * u)) with hK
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
  have hint_lb : IntervalIntegrable (fun t : ℝ => (K * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hlb_val : ∫ t in (0 : ℝ)..1, (K * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947) = (K * (1 + F0 / 6) - 2 * 0.0947) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
    simp only [smul_eq_mul,sub_zero,one_mul]
    congr 2
    have e : (fun t : ℝ => 1 + F0 * t ^ 2 / 2) = fun t => 1 + (F0 / 2) * t ^ 2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have htarget : 2 * (z / Real.pi) * (1.23*(I*u)*(1+F0/6) - 0.0947) =
      (z / Real.pi) * ((K * (1 + F0 / 6) - 2 * 0.0947)) := by
    rw [hK]; ring
  rw [htarget]
  have hzpi : 0 ≤ z / Real.pi := div_nonneg hz.le Real.pi_pos.le
  rcases le_total 0 (l0 - l2) with hy | hy
  · have hmono : ∫ t in (0 : ℝ)..1, (K * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947) ≤ ∫ t in (0 : ℝ)..1, f t :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lb hint_f (by
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
    rw [hlb_val] at hmono
    calc (z / Real.pi) * ((K * (1 + F0 / 6) - 2 * 0.0947)) ≤ (z / Real.pi) * ∫ t in (0 : ℝ)..1, f t :=
          mul_le_mul_of_nonneg_left hmono hzpi
      _ = srPhi l0 l1 l2 z := hphi.symm
      _ ≤ |srPhi l0 l1 l2 z| := le_abs_self _
  · have hmono : ∫ t in (0 : ℝ)..1, (K * (1 + F0 * t ^ 2 / 2) - 2 * 0.0947) ≤ ∫ t in (0 : ℝ)..1, -f t :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lb hint_f.neg (by
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2 hy)
    rw [hlb_val, intervalIntegral.integral_neg] at hmono
    calc (z / Real.pi) * ((K * (1 + F0 / 6) - 2 * 0.0947)) ≤ (z / Real.pi) * -∫ t in (0 : ℝ)..1, f t :=
          mul_le_mul_of_nonneg_left hmono hzpi
      _ = -srPhi l0 l1 l2 z := by rw [hphi]; ring
      _ ≤ |srPhi l0 l1 l2 z| := neg_le_abs _

open MeasureTheory Set
theorem tanAng_lowerS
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
    2 * (z / Real.pi) * (1.23*(I*u)*(1+F0/6) - 0.0947) ≤ |srPhi l0 l1 l2 z| :=
  tanAng_lowerG l0 l1 l2 z F0 I u hz fun t ht =>
    tanAng_pointwiseS l0 l1 l2 z S Sg F0 hz hzl1 hl1S hl0h hl2h hSg hSgl hF0 hF0z t ht
      (htri t ht).1 (htri t ht).2 I u hI_def hu_def

end MinPlus38
end
