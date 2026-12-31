/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2Radial of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSrContactGeom
set_option maxHeartbeats 1800000

/-!
# the cap checker — The radial comparison at the root (ModSr2Radial)

Reference: `radial.md` (equations (9), (10), (11)). Applies only to the
primary (root) product of the main witness; adds no RAM instructions.

## Contents
* `sr2Rad_support` (cone lemma, radial.md "In the cone at the first center"): in a Euclidean cone,
  a barycenter `P₀` of sites `vᵢ` with probability masses `n⁰` satisfies
  `∑ n⁰ᵢ ⟨vᵢ, Q⟩ ≤ |P₀|` for every unit `Q`.
* `sr2Rad_support_scaled`: the same inequality in the normalised scalars of §3 at the main zero
  (`P_H = 0`): `u₀ z - D t / r ≤ r₀`, the left half of (10).
* `sr2Rad_eq9`: (9) from radial stationarity, `P_H = 0` and first variation `P_m ≤ 0`.
* `sr2Rad_r0_le`: `r₀ ≤ u₀ Z` from the angular exclusion at the auxiliary zero (also if `P₀ = 0`).
* `sr2Rad_improve` (scalar core of "Two scalar improvements"): from (9), (10) and the basic bound
  `a ≥ u f / D + b₂ t`, derive `√f ≤ z`, `z_* ≤ z` (hence `z_* ≤ 1`), and the bound (11) on `t`.

The scalar statements take the quantities of radial.md as plain reals with the defining
(in)equalities as hypotheses, so the cap checker instantiates them with its own `P`, `P_m`, `P_{P*}`.
-/

namespace APSPResearch
namespace Modular

open OAI OAI.HyperbolicObstruction

section Sr2Radial

/-- Quadratic expansion of the weighted energy along a ray of a Euclidean cone. -/
theorem sr2Rad_ray_energy {Y : Type*} [MetricSpace Y] (T : ConeData Y)
    {k : ℕ} (v : Fin k → Y) (n : Fin k → ℝ) (hn : ∑ i, n i = 1) (x : Y) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, n i * dist (T.scale s x) (v i) ^ 2 =
      s ^ 2 * T.normSq x - 2 * s * (∑ i, n i * T.pairing (v i) x) +
        ∑ i, n i * T.normSq (v i) := by
  have h1 : ∀ i, dist (T.scale s x) (v i) ^ 2 =
      s ^ 2 * T.normSq x - 2 * s * T.pairing (v i) x + T.normSq (v i) := by
    intro i
    have hr := T.radial_metric s 1 hs zero_le_one x (v i)
    rw [T.scale_one] at hr
    rw [hr]
    unfold ConeData.pairing ConeData.normSq
    rw [dist_comm (v i) x]
    ring
  simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, n i * (s ^ 2 * T.normSq x) = s ^ 2 * T.normSq x := by
    rw [← Finset.sum_mul, hn, one_mul]
  have e2 : ∑ i, n i * (2 * s * T.pairing (v i) x) = 2 * s * ∑ i, n i * T.pairing (v i) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]

/-- **Support inequality** (radial.md): at a barycenter `p₀` (global minimizer of
`∑ nᵢ d(·, vᵢ)²`, `∑ nᵢ = 1`) in a Euclidean cone, `∑ nᵢ ⟨vᵢ, Q⟩ ≤ |p₀|` for every unit `Q`. -/
theorem sr2Rad_support {Y : Type*} [MetricSpace Y] (T : ConeData Y)
    {k : ℕ} (v : Fin k → Y) (n : Fin k → ℝ) (hn : ∑ i, n i = 1) (p0 : Y)
    (hmin : ∀ y : Y, ∑ i, n i * dist p0 (v i) ^ 2 ≤ ∑ i, n i * dist y (v i) ^ 2)
    (Q : Y) (hQ : T.normSq Q = 1) :
    ∑ i, n i * T.pairing (v i) Q ≤ dist T.vertex p0 := by
  set S := ∑ i, n i * T.pairing (v i) Q
  rcases le_or_gt S 0 with hS | hS
  · exact hS.trans dist_nonneg
  have hst := sr_radial_stationarity T v n hn p0 hmin
  have h0 := sr2Rad_ray_energy T v n hn p0 (s := 1) zero_le_one
  have hQe := sr2Rad_ray_energy T v n hn Q (s := S) hS.le
  rw [T.scale_one] at h0
  have h1 := hmin (T.scale S Q)
  rw [h0, hQe, hst, hQ] at h1
  have hsq : S ^ 2 ≤ dist T.vertex p0 ^ 2 := by unfold ConeData.normSq at h1; nlinarith
  exact (sq_le_sq₀ hS.le dist_nonneg).mp hsq

/-- **Left half of (10)** in normalised scalars. Here `Pabs = |P| > 0`, `Pm = P_m`,
`PPs = ε P_{P*}`, `PH = P_H = 0` at the main zero, `P0abs = |P₀|`, and the auxiliary masses are
`n⁰ = m + b(ε u₀ P* + v₀ H*)`, so that `P_{n⁰} = Pm + b u₀ PPs + b v₀ PH`. The hypothesis
`hsupp` is `sr2Rad_support` with `Q = P/|P|` (multiplied through by `|P|`). -/
theorem sr2Rad_support_scaled (G b s1 Pabs Pm PPs PH v0 u0 P0abs : ℝ)
    (hG : 0 < G) (hb : 0 < b) (hs1 : 0 < s1) (hP : 0 < Pabs) (hPH : PH = 0)
    (hsupp : Pm + b * u0 * PPs + b * v0 * PH ≤ Pabs * P0abs) :
    let t := -Pm / (G * b ^ 2)
    let r := Pabs / (s1 * b)
    let D := G / s1 ^ 2
    let z := PPs / (s1 * Pabs)
    let r0 := P0abs / (s1 * b)
    u0 * z - D * t / r ≤ r0 := by
  intro t r D z r0
  subst hPH
  have e : u0 * z - D * t / r = (Pm + b * u0 * PPs) / (Pabs * s1 * b) := by
    simp only [t, r, D, z]; field_simp; ring
  rw [e, show r0 = Pabs * P0abs / (Pabs * s1 * b) by simp only [r0]; field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- `r₀ ≤ u₀ Z` (radial.md): when `P₀ ≠ 0`, (9) at the auxiliary zero gives `r₀ ≤ u₀ z₀` and the
angular argument rules out `z₀ ≥ Z`; when `P₀ = 0`, `r₀ = 0`. -/
theorem sr2Rad_r0_le (r0 u0 z0 Z : ℝ) (hu0 : 0 ≤ u0) (hZ : 0 ≤ Z)
    (h : r0 = 0 ∨ (r0 ≤ u0 * z0 ∧ z0 < Z)) : r0 ≤ u0 * Z := by
  rcases h with h | ⟨h1, h2⟩
  · rw [h]; positivity
  · nlinarith

/-- **(9)** in normalised scalars: with `a = ε P_{P*}/(G b)` (the perpendicular equality of §3),
`D = G/s₁²`, `r = |P|/(s₁ b)`, `t = -P_m/(G b²)`, `z = ε P_{P*}/(s₁ |P|)`, radial stationarity
`|P|² = P_n = P_m + b u ε P_{P*} + b v P_H` with `P_H = 0`, and first variation `P_m ≤ 0`:
`D a = z r`, `D t = (u z - r) r`, `0 ≤ t` and `r ≤ u z`. -/
theorem sr2Rad_eq9 (G b s1 Pabs Pm PPs PH u v : ℝ)
    (hG : 0 < G) (hb : 0 < b) (hs1 : 0 < s1) (hP : 0 < Pabs) (hPH : PH = 0)
    (hPn : Pabs ^ 2 = Pm + b * u * PPs + b * v * PH) (hPm : Pm ≤ 0) :
    let a := PPs / (G * b)
    let t := -Pm / (G * b ^ 2)
    let r := Pabs / (s1 * b)
    let D := G / s1 ^ 2
    let z := PPs / (s1 * Pabs)
    D * a = z * r ∧ D * t = (u * z - r) * r ∧ 0 ≤ t ∧ r ≤ u * z := by
  intro a t r D z
  subst hPH
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hDt : D * t = (u * z - r) * r := by
    simp only [D, t, z, r]; field_simp
    have : -Pm = b * u * PPs - Pabs ^ 2 := by linarith
    rw [this]
  refine ⟨by simp only [D, a, z, r]; field_simp, hDt, ht0, ?_⟩
  have hr0 : 0 < r := by positivity
  have : 0 ≤ (u * z - r) * r := by rw [← hDt]; positivity
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Two scalar improvements** (radial.md, scalar core). Inputs: (9) `D a = z r`,
`D t = (u z - r) r`, `0 < r ≤ u z`, `0 < z ≤ 1`; (10) `u₀ z - D t / r ≤ r₀ ≤ u₀ Z`; the basic bound
`a ≥ u f / D + b₂ t` from (4) retaining `t`; `Z < √f`; `ρ = u₀ / u_max`, `B₂ = b₂ u₀`,
`b ≤ (ρ + B₂)/2`, `b < 1` (`b ≥ 0`, `u_min ≥ 0` not needed). Outputs: `√f ≤ z`; `z_* := Z + (√f - Z)/(1 - b) ≤ z` (so
`z_* ≤ 1`, and `z_*²` may replace `f` in the angular estimate); and (11): for
`T = 1 - Z/z_*` and `0 ≤ b' ≤ B₂` with `b' T < 1`, `t ≥ u₀ T u_min f / (D (1 - b' T))`. -/
theorem sr2Rad_improve (D u umin umax u0 Z f z r a t r0 b2 b : ℝ)
    (hD : 0 < D) (hu : 0 < u) (humin : umin ≤ u) (humax : u ≤ umax)
    (hu0 : 0 < u0) (hZ0 : 0 < Z) (hf : 0 < f) (hZf : Z < Real.sqrt f)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hr0 : 0 < r) (hruz : r ≤ u * z)
    (h9a : D * a = z * r) (h9t : D * t = (u * z - r) * r)
    (h10l : u0 * z - D * t / r ≤ r0) (h10r : r0 ≤ u0 * Z)
    (hbasic : u * f / D + b2 * t ≤ a) (hb2 : 0 ≤ b2)
    (hbρ : b ≤ (u0 / umax + b2 * u0) / 2) (hb1 : b < 1) :
    Real.sqrt f ≤ z ∧ Z + (Real.sqrt f - Z) / (1 - b) ≤ z ∧
      Z + (Real.sqrt f - Z) / (1 - b) ≤ 1 ∧
      ∀ b' : ℝ, 0 ≤ b' → b' ≤ b2 * u0 →
        b' * (1 - Z / (Z + (Real.sqrt f - Z) / (1 - b))) < 1 →
        u0 * (1 - Z / (Z + (Real.sqrt f - Z) / (1 - b))) * umin * f /
          (D * (1 - b' * (1 - Z / (Z + (Real.sqrt f - Z) / (1 - b))))) ≤ t := by
  have humax0 : 0 < umax := lt_of_lt_of_le hu humax
  have hsf := Real.sq_sqrt hf.le
  have hsf0 := Real.sqrt_nonneg f
  set sf := Real.sqrt f
  -- t ≥ 0 and the basic bound in multiplied form
  have ht0 : 0 ≤ t := by
    have : 0 ≤ D * t := by rw [h9t]; exact mul_nonneg (by linarith) hr0.le
    exact (mul_nonneg_iff_of_pos_left hD).mp this
  have hDa : u * f + D * b2 * t ≤ D * a := by
    have := mul_le_mul_of_nonneg_left hbasic hD.le
    rw [mul_add, mul_div_cancel₀ _ hD.ne'] at this; linarith
  have ha0 : 0 < D * a := by nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0, mul_pos hu hf]
  -- √f ≤ z
  have hzf : f ≤ z ^ 2 := by
    have h1 : D * a ≤ u * z ^ 2 := by rw [h9a]; nlinarith
    nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0]
  have hsz : sf ≤ z := by
    rw [show sf = Real.sqrt f from rfl]
    calc Real.sqrt f ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt hzf
      _ = z := Real.sqrt_sq hz0.le
  have hzZ : 0 < z - Z := by linarith
  -- r ≤ u z - u₀ (z - Z)
  have hDtr : D * t / r = u * z - r := by rw [h9t]; field_simp
  have hr_le : r ≤ u * z - u0 * (z - Z) := by rw [hDtr] at h10l; linarith
  -- ρ u ≤ u₀
  have hρ : u0 / umax * u ≤ u0 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ humax0]; nlinarith
  set ρ := u0 / umax
  have hρ0 : 0 ≤ ρ := div_nonneg hu0.le humax0.le
  set X1 := z - ρ * (z - Z)
  set X2 := z - b2 * u0 * (z - Z)
  have hX1 : D * a ≤ u * z * X1 := by
    rw [h9a]
    have : r ≤ u * X1 := by simp only [X1]; nlinarith
    nlinarith
  have htz : u0 * (z - Z) * (D * a) ≤ z * (D * t) := by
    rw [h9a, h9t]
    have : u0 * (z - Z) ≤ u * z - r := by linarith
    nlinarith
  have hX2 : u * f * z ≤ D * a * X2 := by
    simp only [X2]
    have : b2 * u0 * (z - Z) * (D * a) ≤ b2 * (z * (D * t)) := by
      have := mul_le_mul_of_nonneg_left htz hb2; nlinarith
    nlinarith
  have hX2pos : 0 < X2 := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_pos (mul_pos hu hf) hz0, mul_nonpos_of_nonneg_of_nonpos ha0.le hc]
  have hX1pos : 0 < X1 := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hu hz0).le hc]
  have hprod : f ≤ X1 * X2 := by
    have h1 : u * f * z ≤ u * z * X1 * X2 := by nlinarith [mul_le_mul_of_nonneg_right hX1 hX2pos.le]
    have huz : 0 < u * z := mul_pos hu hz0
    nlinarith
  have hamgm : sf ≤ z - (ρ + b2 * u0) / 2 * (z - Z) := by
    have h1 : sf ^ 2 ≤ ((X1 + X2) / 2) ^ 2 := by nlinarith [sq_nonneg (X1 - X2)]
    have h2 : sf ≤ (X1 + X2) / 2 := (sq_le_sq₀ hsf0 (by linarith)).mp h1
    simp only [X1, X2] at h2; linarith
  have hzb : sf ≤ z - b * (z - Z) := by nlinarith
  have hb1' : 0 < 1 - b := by linarith
  have hzstar : Z + (sf - Z) / (1 - b) ≤ z := by
    have : (sf - Z) / (1 - b) ≤ z - Z := by
      rw [div_le_iff₀ hb1']; nlinarith
    linarith
  refine ⟨hsz, hzstar, hzstar.trans hz1, fun b' hb'0 hb'B hb'T => ?_⟩
  set zs := Z + (sf - Z) / (1 - b)
  have hzs : Z < zs := by
    have : 0 < (sf - Z) / (1 - b) := div_pos (by linarith) hb1'
    simp only [zs]; linarith
  have hzs0 : 0 < zs := by linarith
  set T := 1 - Z / zs
  have hT0 : 0 ≤ T := by
    simp only [T]; rw [sub_nonneg, div_le_one hzs0]; linarith
  have hTz : T * z ≤ z - Z := by
    have hZz : Z ≤ Z / zs * z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hzs0]
      exact mul_le_mul_of_nonneg_left hzstar hZ0.le
    simp only [T]; rw [sub_mul, one_mul]; linarith
  -- D t ≥ u₀ T (D a)
  have hDtT : u0 * T * (D * a) ≤ D * t := by
    have h1 : z * (u0 * T * (D * a)) ≤ z * (D * t) := by
      calc z * (u0 * T * (D * a)) = (T * z) * (u0 * (D * a)) := by ring
        _ ≤ (z - Z) * (u0 * (D * a)) :=
            mul_le_mul_of_nonneg_right hTz (mul_nonneg hu0.le ha0.le)
        _ = u0 * (z - Z) * (D * a) := by ring
        _ ≤ z * (D * t) := htz
    exact le_of_mul_le_mul_left h1 hz0
  have hkey : u0 * T * umin * f ≤ D * t * (1 - b' * T) := by
    have h1 : u0 * T * (u * f + D * b2 * t) ≤ u0 * T * (D * a) :=
      mul_le_mul_of_nonneg_left hDa (mul_nonneg hu0.le hT0)
    have h2 : D * t * (b' * T) ≤ D * t * (b2 * u0 * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb'B hT0) (mul_nonneg hD.le ht0)
    have h3 : (u0 * T * f) * umin ≤ (u0 * T * f) * u :=
      mul_le_mul_of_nonneg_left humin (mul_nonneg (mul_nonneg hu0.le hT0) hf.le)
    linarith
  have hden : 0 < D * (1 - b' * T) := mul_pos hD (by linarith)
  rw [div_le_iff₀ hden]; linarith

end Sr2Radial

end Modular
end APSPResearch
