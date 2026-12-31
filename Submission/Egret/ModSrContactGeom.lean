/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactGeom of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZtTri
set_option maxHeartbeats 1800000

/-!
# Contact-Geometry Price Bound — Second Barycenter & IVT Core (ModSrContactGeom)

Formalization of `contacts.md` §1–2:

* **§1 (Comparison form & loss identities):**
  - `sr_sum_loss_eq`: `∑ Lᵢ = V(m) - ∑ mᵢ rᵢ²`.
  - `sr_zeroSum_radSq`: zero-sum radius-squared identity
    `q · r² = qᵀ U m + ∑ qᵢ yᵢ² - 2 ∑ βᵢ(q) (Lᵢ / Bᵢ)`.
  - `sr_secondBary_Pq`: identity (1a) `P_q = U(q, δ) - ∑ βᵢ(q) (Yᵢ - Y'ᵢ)`.
  - `sr_secondBary_sumK_eq`, `sr_secondBary_sumK_le`: identity `∑ Kᵢ - ∑ ξᵢ Lᵢ = P_m`
    (when `P_n = |p₀|²`) and inequality (1b) `∑ Kᵢ ≤ ∑ ξᵢ Lᵢ` (when `P_m ≤ 0`).

* **§2 (Barycenter continuity, radial stationarity, and IVT horizontal zero):**
  - `sr_radial_stationarity`: radial first variation `P_n = |p₀|²` in a Euclidean cone.
  - `sr_barycenter_dist_sq_le`, `sr_barycenter_continuousOn`: stability and continuity of the
    unique weighted barycenter in a CAT(0) space.
  - `sr_PH_endpoint_bounds`, `sr_ivt_horizontal`, `sr_z_lower_bound`: endpoint bounds at
    `v₋, v₊`, IVT zero `P_H(v*) = 0`, and lower bound `z = P_P / |p₀| ≥ √(R - (A C + b₋ C₁)/u)`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology
open OAI OAI.HyperbolicObstruction

/-! ## §1. Comparison form, losses, and zero-sum radius-squared identity -/

section LossIdentities

/-- `βᵢ(u) = (1/2) ∑ uⱼ/tⱼ - uᵢ/tᵢ`. -/
noncomputable def srBeta (t u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (u 0 / t 0 + u 1 / t 1 + u 2 / t 2) / 2 - u i / t i

theorem srBeta_add_pair (t u : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (ht : t k ≠ 0) :
    t k * (srBeta t u i + srBeta t u j) = u k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
    (simp only [srBeta, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at ht ⊢; field_simp; ring)

theorem srBeta_linear (t u v : Fin 3 → ℝ) (a b : ℝ) (i : Fin 3) :
    srBeta t (fun j => a * u j + b * v j) i = a * srBeta t u i + b * srBeta t v i := by
  unfold srBeta; ring

theorem srBeta_sub (t u v : Fin 3 → ℝ) (i : Fin 3) :
    srBeta t (fun j => u j - v j) i = srBeta t u i - srBeta t v i := by
  unfold srBeta; ring

/-- `yᵢ² = G / (4 tᵢ²) = e tⱼ t_k / (4 tᵢ)` where `G = e t₀ t₁ t₂`. -/
noncomputable def srYSq (t : Fin 3 → ℝ) (e : ℝ) (i : Fin 3) : ℝ :=
  e * t 0 * t 1 * t 2 / (4 * t i ^ 2)

/-- Off-diagonal entry `U_{ij} = s_k² - e t_k (2 - s_k)² / (tᵢ tⱼ)` (0 on diagonal). -/
noncomputable def srUEntry (s t : Fin 3 → ℝ) (e : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 0
  else
    let k := zbThird i j
    s k ^ 2 - e * t k * (2 - s k) ^ 2 / (t i * t j)

/-- Bilinear form `U(a, b) = -aᵀ U b / 2`. -/
noncomputable def srUForm (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, a i * srUEntry s t e i j * b j) / 2

theorem srUEntry_symm (s t : Fin 3 → ℝ) (e : ℝ) (i j : Fin 3) :
    srUEntry s t e i j = srUEntry s t e j i := by
  by_cases h : i = j
  · subst h; rfl
  · unfold srUEntry
    rw [ite_eq_right_iff.mpr (fun heq => absurd heq h),
      ite_eq_right_iff.mpr (fun heq => absurd heq (Ne.symm h)), zbThird_comm]
    ring

theorem srUForm_symm (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) :
    srUForm s t e a b = srUForm s t e b a := by
  unfold srUForm
  congr 1; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [srUEntry_symm]; ring

theorem srUForm_add_right (s t : Fin 3 → ℝ) (e : ℝ) (a b c : Fin 3 → ℝ) :
    srUForm s t e a (fun i => b i + c i) = srUForm s t e a b + srUForm s t e a c := by
  unfold srUForm
  have : ∀ i j, a i * srUEntry s t e i j * (b j + c j) =
      a i * srUEntry s t e i j * b j + a i * srUEntry s t e i j * c j := fun i j => by ring
  simp_rw [this, Finset.sum_add_distrib]; ring

theorem srUForm_smul_right (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) (c : ℝ) :
    srUForm s t e a (fun i => c * b i) = c * srUForm s t e a b := by
  unfold srUForm
  have : ∀ i j, a i * srUEntry s t e i j * (c * b j) =
      c * (a i * srUEntry s t e i j * b j) := fun i j => by ring
  simp_rw [this, ← Finset.mul_sum]; ring

theorem srUForm_add_left (s t : Fin 3 → ℝ) (e : ℝ) (a b c : Fin 3 → ℝ) :
    srUForm s t e (fun i => a i + b i) c = srUForm s t e a c + srUForm s t e b c := by
  rw [srUForm_symm, srUForm_add_right, srUForm_symm s t e c a, srUForm_symm s t e c b]

theorem srUForm_smul_left (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) (c : ℝ) :
    srUForm s t e (fun i => c * a i) b = c * srUForm s t e a b := by
  rw [srUForm_symm, srUForm_smul_right, srUForm_symm]

/-- `V(m) = mᵀ U m / 2 + ∑ mᵢ yᵢ²`. -/
noncomputable def srV (s t : Fin 3 → ℝ) (e : ℝ) (m : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, m i * srUEntry s t e i j * m j) / 2 +
    ∑ i : Fin 3, m i * srYSq t e i

theorem srV_eq_zbVt (s t : Fin 3 → ℝ) (e : ℝ) (m : Fin 3 → ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) :
    srV s t e m = zbVt (s 0) (s 1) (s 2) (m 0) (m 1) (m 2) (t 0) (t 1) (t 2) e := by
  unfold srV zbVt srUEntry srYSq
  simp only [Fin.sum_univ_three, ↓reduceIte, Fin.isValue]
  have hne : ∀ (a b : Fin 3), a ≠ b → (if a = b then (0 : ℝ) else
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b)) =
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b) :=
    fun a b h => ite_eq_right_iff.mpr fun heq => absurd heq h
  simp only [hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide), hne 1 2 (by decide),
    hne 2 0 (by decide), hne 2 1 (by decide)]
  have a01 : zbThird 0 1 = 2 := rfl
  have a02 : zbThird 0 2 = 1 := rfl
  have a10 : zbThird 1 0 = 2 := rfl
  have a12 : zbThird 1 2 = 0 := rfl
  have a20 : zbThird 2 0 = 1 := rfl
  have a21 : zbThird 2 1 = 0 := rfl
  rw [a01, a02, a10, a12, a20, a21]
  have hs0 : 2 - s 0 = (t 1 + t 2) / 2 := by linarith
  have hs1 : 2 - s 1 = (t 0 + t 2) / 2 := by linarith
  have hs2 : 2 - s 2 = (t 0 + t 1) / 2 := by linarith
  have hm0 : m 0 = 1 - m 1 - m 2 := by linarith
  rw [hs0, hs1, hs2, hm0]
  field_simp
  ring

/-- Divided loss `Y_k = L_k / B_k = tᵢ tⱼ B_k E_k + λ_k`. -/
noncomputable def srDivLoss (t m D E : Fin 3 → ℝ) (e : ℝ) (k : Fin 3) : ℝ :=
  let σ := zbSig (t 0) (t 1) (t 2) (E 0) (E 1) (E 2)
  match k with
  | 0 => t 1 * t 2 * srBeta t m 0 * E 0 + zbLam e (t 1) (t 2) (D 1) (D 2) (m 0) σ
  | 1 => t 0 * t 2 * srBeta t m 1 * E 1 + zbLam e (t 0) (t 2) (D 0) (D 2) (m 1) σ
  | 2 => t 0 * t 1 * srBeta t m 2 * E 2 + zbLam e (t 0) (t 1) (D 0) (D 1) (m 2) σ

/-- Loss `L_k = B_k · (L_k / B_k)`. -/
noncomputable def srLoss (t m D E : Fin 3 → ℝ) (e : ℝ) (k : Fin 3) : ℝ :=
  srBeta t m k * srDivLoss t m D E e k

/-- `∑ L_k = V(m) - ∑ mᵢ rᵢ²`. -/
theorem sr_sum_loss_eq (s t m r d : Fin 3 → ℝ) (e : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) :
    let D := zbD m r d
    let E := fun k => s k ^ 2 - d k ^ 2
    ∑ k : Fin 3, srLoss t m D E e k = srV s t e m - ∑ i : Fin 3, m i * r i ^ 2 := by
  intro D E
  rw [srV_eq_zbVt s t e m he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm]
  have hR : ∑ i : Fin 3, m i * r i ^ 2 =
      zbR2 (s 0) (s 1) (s 2) (m 0) (m 1) (m 2) (D 0) (D 1) (D 2) (E 0) (E 1) (E 2) := by
    simp only [zbR2, D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (0 : Fin 3) ≠ 1 by decide), zbG_ne r d (show (0 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (1 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (1 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (2 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (2 : Fin 3) ≠ 1 by decide)]
    have a01 : zbThird 0 1 = 2 := rfl
    have a02 : zbThird 0 2 = 1 := rfl
    have a10 : zbThird 1 0 = 2 := rfl
    have a12 : zbThird 1 2 = 0 := rfl
    have a20 : zbThird 2 0 = 1 := rfl
    have a21 : zbThird 2 1 = 0 := rfl
    rw [a01, a02, a10, a12, a20, a21]
    have hm0 : m 0 = 1 - m 1 - m 2 := by linarith
    rw [hm0]; ring
  rw [hR]
  simp only [Fin.sum_univ_three, srLoss, srDivLoss, srBeta, zbVt, zbR2, zbLam, zbSig]
  field_simp
  ring

/-- **Zero-sum radius-squared identity** (`contacts.md` §2):
for every zero-sum `q`, `q · r² = qᵀ U m + ∑ qᵢ yᵢ² - 2 ∑ βᵢ(q) (Lᵢ / Bᵢ)`. -/
theorem sr_zeroSum_radSq (s t m r d q : Fin 3 → ℝ) (e : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hq : q 0 + q 1 + q 2 = 0) :
    let D := zbD m r d
    let E := fun k => s k ^ 2 - d k ^ 2
    ∑ i : Fin 3, q i * r i ^ 2 =
      (∑ i : Fin 3, ∑ j : Fin 3, q i * srUEntry s t e i j * m j) +
        (∑ i : Fin 3, q i * srYSq t e i) -
        2 * ∑ k : Fin 3, srBeta t q k * srDivLoss t m D E e k := by
  intro D E
  have hD0 : D 0 = -(m 0 * r 0 ^ 2 + m 1 * ((r 0 ^ 2 + r 1 ^ 2 - (s 2 ^ 2 - E 2)) / 2) +
      m 2 * ((r 0 ^ 2 + r 2 ^ 2 - (s 1 ^ 2 - E 1)) / 2)) := by
    simp only [D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (0 : Fin 3) ≠ 1 by decide), zbG_ne r d (show (0 : Fin 3) ≠ 2 by decide)]
    have a01 : zbThird 0 1 = 2 := rfl
    have a02 : zbThird 0 2 = 1 := rfl
    rw [a01, a02]; ring
  have hD1 : D 1 = -(m 0 * ((r 1 ^ 2 + r 0 ^ 2 - (s 2 ^ 2 - E 2)) / 2) + m 1 * r 1 ^ 2 +
      m 2 * ((r 1 ^ 2 + r 2 ^ 2 - (s 0 ^ 2 - E 0)) / 2)) := by
    simp only [D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (1 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (1 : Fin 3) ≠ 2 by decide)]
    have a10 : zbThird 1 0 = 2 := rfl
    have a12 : zbThird 1 2 = 0 := rfl
    rw [a10, a12]; ring
  have hD2 : D 2 = -(m 0 * ((r 2 ^ 2 + r 0 ^ 2 - (s 1 ^ 2 - E 1)) / 2) +
      m 1 * ((r 2 ^ 2 + r 1 ^ 2 - (s 0 ^ 2 - E 0)) / 2) + m 2 * r 2 ^ 2) := by
    simp only [D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (2 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (2 : Fin 3) ≠ 1 by decide)]
    have a20 : zbThird 2 0 = 1 := rfl
    have a21 : zbThird 2 1 = 0 := rfl
    rw [a20, a21]; ring
  simp only [Fin.sum_univ_three, srUEntry, srYSq, srDivLoss, srBeta, zbLam, zbSig, ↓reduceIte,
    Fin.isValue]
  have hne : ∀ (a b : Fin 3), a ≠ b → (if a = b then (0 : ℝ) else
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b)) =
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b) :=
    fun a b h => ite_eq_right_iff.mpr fun heq => absurd heq h
  simp only [hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide), hne 1 2 (by decide),
    hne 2 0 (by decide), hne 2 1 (by decide)]
  have a01 : zbThird 0 1 = 2 := rfl
  have a02 : zbThird 0 2 = 1 := rfl
  have a10 : zbThird 1 0 = 2 := rfl
  have a12 : zbThird 1 2 = 0 := rfl
  have a20 : zbThird 2 0 = 1 := rfl
  have a21 : zbThird 2 1 = 0 := rfl
  rw [a01, a02, a10, a12, a20, a21, hD0, hD1, hD2]
  have hs0 : 2 - s 0 = (t 1 + t 2) / 2 := by linarith
  have hs1 : 2 - s 1 = (t 0 + t 2) / 2 := by linarith
  have hs2 : 2 - s 2 = (t 0 + t 1) / 2 := by linarith
  have hm0 : m 0 = 1 - m 1 - m 2 := by linarith
  have hq0 : q 0 = -q 1 - q 2 := by linarith
  rw [hs0, hs1, hs2, hm0, hq0]
  field_simp
  ring

/-- **Identity (1a)** (`contacts.md` §2):
for any zero-sum `q` and second barycenter `p₀` with `r'ᵢ² = rᵢ² - 2 Pᵢ + |p₀|²`,
`P_q = U(q, δ) - ∑ βᵢ(q) (Yᵢ - Y'ᵢ)`. -/
theorem sr_secondBary_Pq (s t m n r r' d d' q : Fin 3 → ℝ) (e : ℝ) (P : Fin 3 → ℝ) (normSqP0 : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hn : n 0 + n 1 + n 2 = 1) (hq : q 0 + q 1 + q 2 = 0)
    (hr' : ∀ i, r' i ^ 2 = r i ^ 2 - 2 * P i + normSqP0) :
    let δ := fun i => n i - m i
    let Y := srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    ∑ i : Fin 3, q i * P i =
      srUForm s t e q δ - ∑ k : Fin 3, srBeta t q k * (Y k - Y' k) := by
  intro δ Y Y'
  have h1 := sr_zeroSum_radSq s t m r d q e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm hq
  have h2 := sr_zeroSum_radSq s t n r' d' q e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hn hq
  have hdiff : ∑ i : Fin 3, q i * r i ^ 2 - ∑ i : Fin 3, q i * r' i ^ 2 =
      2 * ∑ i : Fin 3, q i * P i := by
    have : ∀ i, q i * r i ^ 2 - q i * r' i ^ 2 = 2 * (q i * P i) - q i * normSqP0 := by
      intro i; rw [hr' i]; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hq' : ∑ i : Fin 3, q i = 0 := by simpa [Fin.sum_univ_three] using hq
    rw [hq', zero_mul, sub_zero]
  have hU : (∑ i : Fin 3, ∑ j : Fin 3, q i * srUEntry s t e i j * m j) -
      (∑ i : Fin 3, ∑ j : Fin 3, q i * srUEntry s t e i j * n j) =
      2 * srUForm s t e q δ := by
    unfold srUForm
    have : ∀ i j, q i * srUEntry s t e i j * m j - q i * srUEntry s t e i j * n j =
        -(q i * srUEntry s t e i j * δ j) := by intro i j; simp only [δ]; ring
    simp_rw [← Finset.sum_sub_distrib, this, Finset.sum_neg_distrib]
    ring
  have hB : ∑ k : Fin 3, srBeta t q k * Y k - ∑ k : Fin 3, srBeta t q k * Y' k =
      ∑ k : Fin 3, srBeta t q k * (Y k - Y' k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  dsimp only [Y, Y'] at hB ⊢
  linarith [h1, h2, hdiff, hU, hB]

/-- **Identity behind (1b)** (`contacts.md` §2):
when `P_n = |p₀|²`, `∑ Kᵢ - ∑ ξᵢ Lᵢ = P_m`, where `Kᵢ = Bᵢ Y'ᵢ` and `ξᵢ Lᵢ = B'ᵢ Yᵢ`. -/
theorem sr_secondBary_sumK_eq (s t m n r r' d d' : Fin 3 → ℝ) (e : ℝ) (P : Fin 3 → ℝ)
    (normSqP0 : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hn : n 0 + n 1 + n 2 = 1)
    (hr' : ∀ i, r' i ^ 2 = r i ^ 2 - 2 * P i + normSqP0)
    (hPn : ∑ i : Fin 3, n i * P i = normSqP0) :
    let Y := srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    ∑ k : Fin 3, srBeta t m k * Y' k - ∑ k : Fin 3, srBeta t n k * Y k =
      ∑ i : Fin 3, m i * P i := by
  intro Y Y'
  set δ : Fin 3 → ℝ := fun i => n i - m i
  have hδ : δ 0 + δ 1 + δ 2 = 0 := by simp only [δ]; linarith
  have hLm := sr_sum_loss_eq s t m r d e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm
  have hLn := sr_sum_loss_eq s t n r' d' e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hn
  have hPδ := sr_secondBary_Pq s t m n r r' d d' δ e P normSqP0 he ht0 ht1 ht2 hpt0 hpt1 hpt2
    hm hn hδ hr'
  have hδr := sr_zeroSum_radSq s t m r d δ e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm hδ
  have hVnVm : srV s t e n - srV s t e m =
      (∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * m j) -
        srUForm s t e δ δ + ∑ i : Fin 3, δ i * srYSq t e i := by
    unfold srV srUForm
    have hsym : ∑ i : Fin 3, ∑ j : Fin 3, m i * srUEntry s t e i j * δ j =
        ∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * m j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [srUEntry_symm]; ring
    have hsplit : ∀ i j, n i * srUEntry s t e i j * n j - m i * srUEntry s t e i j * m j =
        δ i * srUEntry s t e i j * m j + m i * srUEntry s t e i j * δ j +
          δ i * srUEntry s t e i j * δ j := by
      intro i j; simp only [δ]; ring
    have hlin : ∀ i, n i * srYSq t e i - m i * srYSq t e i = δ i * srYSq t e i := by
      intro i; simp only [δ]; ring
    have hsub1 : (∑ i : Fin 3, ∑ j : Fin 3, n i * srUEntry s t e i j * n j) -
        (∑ i : Fin 3, ∑ j : Fin 3, m i * srUEntry s t e i j * m j) =
        2 * (∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * m j) +
          (∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * δ j) := by
      simp_rw [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib]
      linarith
    have hsub2 : ∑ i : Fin 3, n i * srYSq t e i - ∑ i : Fin 3, m i * srYSq t e i =
        ∑ i : Fin 3, δ i * srYSq t e i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hlin i
    linarith
  have hrDiff : ∑ i : Fin 3, n i * r' i ^ 2 - ∑ i : Fin 3, m i * r i ^ 2 =
      ∑ i : Fin 3, δ i * r i ^ 2 - normSqP0 := by
    have h1 : ∀ i, n i * r' i ^ 2 = n i * r i ^ 2 - 2 * (n i * P i) + n i * normSqP0 := by
      intro i; rw [hr' i]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hn' : ∑ i : Fin 3, n i = 1 := by simpa [Fin.sum_univ_three] using hn
    rw [hn', one_mul, hPn]
    have h2 : ∑ i : Fin 3, n i * r i ^ 2 - ∑ i : Fin 3, m i * r i ^ 2 =
        ∑ i : Fin 3, δ i * r i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [δ]; ring
    linarith
  have hβδ : ∀ k, srBeta t δ k = srBeta t n k - srBeta t m k := fun k => srBeta_sub t n m k
  have hS1 : ∑ k : Fin 3, srBeta t δ k * Y k =
      ∑ k : Fin 3, srBeta t n k * Y k - ∑ k : Fin 3, srBeta t m k * Y k := by
    simp_rw [hβδ, sub_mul, Finset.sum_sub_distrib]
  have hS2 : ∑ k : Fin 3, srBeta t δ k * (Y k - Y' k) =
      (∑ k : Fin 3, srBeta t n k * Y k - ∑ k : Fin 3, srBeta t m k * Y k) -
        (∑ k : Fin 3, srBeta t n k * Y' k - ∑ k : Fin 3, srBeta t m k * Y' k) := by
    simp_rw [hβδ, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hPm : ∑ i : Fin 3, m i * P i = normSqP0 - ∑ i : Fin 3, δ i * P i := by
    have : ∑ i : Fin 3, δ i * P i = ∑ i : Fin 3, n i * P i - ∑ i : Fin 3, m i * P i := by
      simp only [δ, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hLm' : ∑ k : Fin 3, srBeta t m k * Y k = srV s t e m - ∑ i : Fin 3, m i * r i ^ 2 := hLm
  have hLn' : ∑ k : Fin 3, srBeta t n k * Y' k = srV s t e n - ∑ i : Fin 3, n i * r' i ^ 2 := hLn
  dsimp only [Y, Y', δ] at hPδ hδr hS1 hS2 hPm hLm' hLn' ⊢
  linarith

/-- **Inequality (1b)**: `∑ Kᵢ ≤ ∑ ξᵢ Lᵢ` whenever `P_m ≤ 0`. -/
theorem sr_secondBary_sumK_le (s t m n r r' d d' : Fin 3 → ℝ) (e : ℝ) (P : Fin 3 → ℝ)
    (normSqP0 : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hn : n 0 + n 1 + n 2 = 1)
    (hr' : ∀ i, r' i ^ 2 = r i ^ 2 - 2 * P i + normSqP0)
    (hPn : ∑ i : Fin 3, n i * P i = normSqP0)
    (hPm : ∑ i : Fin 3, m i * P i ≤ 0) :
    let Y := srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    ∑ k : Fin 3, srBeta t m k * Y' k ≤ ∑ k : Fin 3, srBeta t n k * Y k := by
  have := sr_secondBary_sumK_eq s t m n r r' d d' e P normSqP0 he ht0 ht1 ht2 hpt0 hpt1 hpt2
    hm hn hr' hPn
  linarith

end LossIdentities

/-! ## §2. Barycenter continuity, radial stationarity, and IVT horizontal zero -/

section BarycenterIVT

/-- **Radial stationarity** (`P_n = |p₀|²`): at a weighted barycenter `p₀` of points `vᵢ`
in a Euclidean cone `(Y, T)` with `∑ nᵢ = 1`, we have `∑ nᵢ ⟨vᵢ, p₀⟩ = |p₀|²`. -/
theorem sr_radial_stationarity {Y : Type*} [MetricSpace Y] (T : ConeData Y)
    {k : ℕ} (v : Fin k → Y) (n : Fin k → ℝ) (hn : ∑ i, n i = 1) (p0 : Y)
    (hmin : ∀ y : Y, ∑ i, n i * dist p0 (v i) ^ 2 ≤ ∑ i, n i * dist y (v i) ^ 2) :
    ∑ i, n i * T.pairing (v i) p0 = T.normSq p0 := by
  have hquad : ∀ s : ℝ, 0 ≤ s →
      ∑ i, n i * dist (T.scale s p0) (v i) ^ 2 =
        s ^ 2 * T.normSq p0 - 2 * s * (∑ i, n i * T.pairing (v i) p0) +
          ∑ i, n i * T.normSq (v i) := by
    intro s hs
    have h1 : ∀ i, dist (T.scale s p0) (v i) ^ 2 =
        s ^ 2 * T.normSq p0 - 2 * s * T.pairing (v i) p0 + T.normSq (v i) := by
      intro i
      have hr := T.radial_metric s 1 hs zero_le_one p0 (v i)
      rw [T.scale_one] at hr
      rw [hr]
      unfold ConeData.pairing ConeData.normSq
      rw [dist_comm (v i) p0]
      ring
    simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ i, n i * (s ^ 2 * T.normSq p0) = s ^ 2 * T.normSq p0 := by
      rw [← Finset.sum_mul, hn, one_mul]
    have e2 : ∑ i, n i * (2 * s * T.pairing (v i) p0) =
        2 * s * ∑ i, n i * T.pairing (v i) p0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
  have hge : ∀ s : ℝ, 0 ≤ s →
      0 ≤ (s - 1) ^ 2 * T.normSq p0 + 2 * (s - 1) * (T.normSq p0 - ∑ i, n i * T.pairing (v i) p0) := by
    intro s hs
    have h1 := hmin (T.scale s p0)
    have h0 := hquad 1 zero_le_one
    rw [T.scale_one] at h0
    rw [h0, hquad s hs] at h1
    linarith
  set Δ := T.normSq p0 - ∑ i, n i * T.pairing (v i) p0
  by_contra hne
  have hΔ : Δ ≠ 0 := fun h => hne (by linarith)
  set M := T.normSq p0 + 1
  have hM : 0 < M := by have := T.normSq_nonneg p0; linarith
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · set ε := min 1 (-Δ / M)
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) hM)
    have hεM : ε ≤ -Δ / M := min_le_right _ _
    have h1 := hge (1 + ε) (by linarith)
    simp only [add_sub_cancel_left] at h1
    have h2 : ε * M ≤ -Δ := by rwa [le_div_iff₀ hM] at hεM
    have h3 : ε * T.normSq p0 < -Δ := by nlinarith
    nlinarith
  · set ε := min (1 / 2) (Δ / M)
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hgt hM)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hεM : ε ≤ Δ / M := min_le_right _ _
    have h1 := hge (1 - ε) (by linarith)
    have hs : (1 - ε) - 1 = -ε := by ring
    rw [hs] at h1
    have h2 : ε * M ≤ Δ := by rwa [le_div_iff₀ hM] at hεM
    have h3 : ε * T.normSq p0 < Δ := by nlinarith
    nlinarith

/-- **Barycenter stability** in a CAT(0) space: if `p, q` minimize `∑ wᵢ d(·, vᵢ)²` and
`∑ w'ᵢ d(·, vᵢ)²` respectively (with `∑ wᵢ = ∑ w'ᵢ = 1`, `wᵢ, w'ᵢ ≥ 0`), then
`dist p q ^ 2 ≤ ∑ (wᵢ - w'ᵢ) (dist q (vᵢ)² - dist p (vᵢ)²)`. -/
theorem sr_barycenter_dist_sq_le {Y : Type*} [MetricSpace Y] (hY : CATZero Y)
    {k : ℕ} (v : Fin k → Y) (w w' : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hsw : ∑ i, w i = 1) (hsw' : ∑ i, w' i = 1)
    (p q : Y)
    (hp : ∀ y, ∑ i, w i * dist p (v i) ^ 2 ≤ ∑ i, w i * dist y (v i) ^ 2)
    (hq : ∀ y, ∑ i, w' i * dist q (v i) ^ 2 ≤ ∑ i, w' i * dist y (v i) ^ 2) :
    dist p q ^ 2 ≤
      ∑ i, (w i - w' i) * (dist q (v i) ^ 2 - dist p (v i) ^ 2) := by
  set m := CATZero.segment hY p q (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcn : ∀ i, dist m (v i) ^ 2 ≤ (dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
    intro i
    have := CATZero.segment_cn hY p q (v i) hhalf
    rw [dist_comm (v i) m, dist_comm (v i) p, dist_comm (v i) q] at this
    linarith
  have h1 : ∑ i, w i * dist p (v i) ^ 2 ≤
      (∑ i, w i * dist p (v i) ^ 2 + ∑ i, w i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
    calc ∑ i, w i * dist p (v i) ^ 2
        ≤ ∑ i, w i * dist m (v i) ^ 2 := hp m
      _ ≤ ∑ i, w i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcn i) (hw i)
      _ = (∑ i, w i * dist p (v i) ^ 2 + ∑ i, w i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
          have heq : ∀ i, w i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) =
              (w i * dist p (v i) ^ 2 + w i * dist q (v i) ^ 2) / 2 - w i * (dist p q ^ 2 / 4) :=
            fun i => by ring
          simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
            ← Finset.sum_mul, hsw, one_mul]
  have h2 : ∑ i, w' i * dist q (v i) ^ 2 ≤
      (∑ i, w' i * dist p (v i) ^ 2 + ∑ i, w' i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
    calc ∑ i, w' i * dist q (v i) ^ 2
        ≤ ∑ i, w' i * dist m (v i) ^ 2 := hq m
      _ ≤ ∑ i, w' i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcn i) (hw' i)
      _ = (∑ i, w' i * dist p (v i) ^ 2 + ∑ i, w' i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
          have heq : ∀ i, w' i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) =
              (w' i * dist p (v i) ^ 2 + w' i * dist q (v i) ^ 2) / 2 - w' i * (dist p q ^ 2 / 4) :=
            fun i => by ring
          simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
            ← Finset.sum_mul, hsw', one_mul]
  have h3 : ∑ i, (w i - w' i) * (dist q (v i) ^ 2 - dist p (v i) ^ 2) =
      (∑ i, w i * dist q (v i) ^ 2 - ∑ i, w i * dist p (v i) ^ 2) +
        (∑ i, w' i * dist p (v i) ^ 2 - ∑ i, w' i * dist q (v i) ^ 2) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  linarith

/-- **Continuity of the weighted barycenter** along a continuous family of weights on `S`. -/
theorem sr_barycenter_continuousOn {Y : Type*} [MetricSpace Y] (hY : CATZero Y)
    {k : ℕ} (v : Fin k → Y) (w : ℝ → Fin k → ℝ) (p : ℝ → Y) (S : Set ℝ)
    (hwc : ∀ i, ContinuousOn (fun t => w t i) S)
    (hw0 : ∀ t ∈ S, ∀ i, 0 ≤ w t i)
    (hsw : ∀ t ∈ S, ∑ i, w t i = 1)
    (hp : ∀ t ∈ S, ∀ y, ∑ i, w t i * dist (p t) (v i) ^ 2 ≤ ∑ i, w t i * dist y (v i) ^ 2) :
    ContinuousOn p S := by
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
    have h1 := sr_barycenter_dist_sq_le hY v (w t) (w t0) (hw0 t ht) (hw0 t0 ht0)
      (hsw t ht) (hsw t0 ht0) (p t) (p t0) (hp t ht) (hp t0 ht0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    have : dist (p t) (p t0) = 0 := by nlinarith [dist_nonneg (x := p t) (y := p t0)]
    linarith
  have htri : ∀ t i, |dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2| ≤
      dist (p t) (p t0) ^ 2 + 2 * dist (p t) (p t0) * dist (p t0) (v i) := by
    intro t i
    have h1 := abs_dist_sub_le (p t) (p t0) (v i)
    have h2 : dist (p t) (v i) + dist (p t0) (v i) ≤ dist (p t) (p t0) + 2 * dist (p t0) (v i) := by
      linarith [dist_triangle (p t) (p t0) (v i)]
    rw [sq_sub_sq, abs_mul]
    have habs : |dist (p t) (v i) + dist (p t0) (v i)| = dist (p t) (v i) + dist (p t0) (v i) :=
      abs_of_nonneg (by positivity)
    rw [habs]
    calc (dist (p t) (v i) + dist (p t0) (v i)) * |dist (p t) (v i) - dist (p t0) (v i)|
        ≤ (dist (p t) (p t0) + 2 * dist (p t0) (v i)) * dist (p t) (p t0) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = dist (p t) (p t0) ^ 2 + 2 * dist (p t) (p t0) * dist (p t0) (v i) := by ring
  set S0 := ∑ i, dist (p t0) (v i)
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun i _ => dist_nonneg
  set η := min (1 / (2 * (k : ℝ) + 2)) (ε / (4 * S0 + 2))
  have hη : 0 < η := lt_min (by positivity) (div_pos hε (by positivity))
  have hδi : ∀ i : Fin k, ∃ δ > 0, ∀ t ∈ S, dist t t0 < δ → |w t i - w t0 i| < η := by
    intro i
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hwc i t0 ht0) η hη
    exact ⟨δ, hδ, fun t ht hdt => by simpa [Real.dist_eq] using h ht hdt⟩
  choose δ hδpos hδspec using hδi
  set δmin := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ δ
  have hδmin : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ => hδpos i
  refine ⟨δmin, hδmin, fun t ht hdt => ?_⟩
  have hwi : ∀ i, |w t i - w t0 i| < η := fun i =>
    hδspec i t ht (lt_of_lt_of_le hdt (Finset.inf'_le _ (Finset.mem_univ i)))
  have hstab := sr_barycenter_dist_sq_le hY v (w t0) (w t) (hw0 t0 ht0) (hw0 t ht)
    (hsw t0 ht0) (hsw t ht) (p t0) (p t) (hp t0 ht0) (hp t ht)
  rw [dist_comm (p t0) (p t)] at hstab
  set D := dist (p t) (p t0)
  have hD0 : 0 ≤ D := dist_nonneg
  have hsum_le : ∑ i, (w t0 i - w t i) * (dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2) ≤
      η * ((k : ℝ) * D ^ 2 + 2 * D * S0) := by
    calc ∑ i, (w t0 i - w t i) * (dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2)
        ≤ ∑ i, |w t0 i - w t i| * |dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2| :=
          Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ i, η * (D ^ 2 + 2 * D * dist (p t0) (v i)) :=
          Finset.sum_le_sum fun i _ => by
            apply mul_le_mul _ (htri t i) (abs_nonneg _) hη.le
            rw [abs_sub_comm]; exact (hwi i).le
      _ = η * ((k : ℝ) * D ^ 2 + 2 * D * S0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hηk : η * (k : ℝ) ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (k : ℝ) + 2) := min_le_left _ _
    have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have h2 : η * (2 * (k : ℝ) + 2) ≤ 1 := (le_div_iff₀ hk1).mp h1
    nlinarith
  have hηS : η * (4 * S0 + 2) ≤ ε := by
    have h1 : η ≤ ε / (4 * S0 + 2) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp h1
  have hDsq : D ^ 2 / 2 ≤ 2 * η * S0 * D := by nlinarith
  by_cases hDz : D = 0
  · linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    have hDle : D ≤ 4 * η * S0 := by nlinarith
    have : 4 * η * S0 < ε := by nlinarith
    linarith

/-- Standard horizontal vectors `H = (-1/2, 1, -1/2)` and `Z = (-1, 0, 1)`. -/
noncomputable def srHvec : Fin 3 → ℝ := ![-1 / 2, 1, -1 / 2]
def srZ : Fin 3 → ℝ := ![-1, 0, 1]

theorem srHvec_sum : srHvec 0 + srHvec 1 + srHvec 2 = 0 := by simp [srHvec]; ring
theorem srZ_sum : srZ 0 + srZ 1 + srZ 2 = 0 := by simp [srZ]

/-- Orthogonalized vector `P = Z - a H` with `a = U(H, Z) / U(H, H)`. -/
noncomputable def srPvec (a : ℝ) : Fin 3 → ℝ := fun i => srZ i - a * srHvec i

theorem srP_sum (a : ℝ) : srPvec a 0 + srPvec a 1 + srPvec a 2 = 0 := by
  simp only [srPvec, srZ, srHvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- **Endpoint bounds for `P_H` at `v₋` and `v₊`** (`contacts.md` §2 lines 99–106). -/
theorem sr_PH_endpoint_bounds (h C M r_ q0 vl vh : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hr : 0 ≤ r_) (hq0 : 0 ≤ q0)
    (hden : 0 < h - C * M * r_)
    (hvl : vl = -C * (r_ + M * q0) / (h - C * M * r_))
    (hvh : vh = C * (M + r_ * q0) / (h - C * M * r_)) :
    vl ≤ 0 ∧ 0 ≤ vh ∧
      0 ≤ h * vh - M * C - r_ * C * (q0 + M * vh) ∧
      h * vl + r_ * C + M * C * (q0 - r_ * vl) ≤ 0 := by
  have hvl0 : vl ≤ 0 := by
    rw [hvl, div_nonpos_iff]; right
    have : 0 ≤ C * (r_ + M * q0) := by positivity
    exact ⟨by linarith, hden.le⟩
  have hvh0 : 0 ≤ vh := by
    rw [hvh]; positivity
  refine ⟨hvl0, hvh0, ?_, ?_⟩
  · have : (h - C * M * r_) * vh = C * (M + r_ * q0) := by
      rw [hvh]; exact mul_div_cancel₀ _ hden.ne'
    linarith
  · have : (h - C * M * r_) * vl = -C * (r_ + M * q0) := by
      rw [hvl]; exact mul_div_cancel₀ _ hden.ne'
    linarith

/-- **IVT existence of horizontal zero `v* ∈ [v₋, v₊]` and lower bound on `z = P_P / |p₀|`**
(`contacts.md` §2 lines 91–120). -/
theorem sr_ivt_horizontal
    (h R u C M r_ A b_ vl vh : ℝ)
    (hu : 0 < u) (hC : 0 ≤ C) (hM : 0 ≤ M) (hr : 0 ≤ r_) (hA : 0 ≤ A) (hb : 0 ≤ b_)
    (hden : 0 < h - C * M * r_)
    (hvl : vl = -C * (r_ + M * (1 + u * A)) / (h - C * M * r_))
    (hvh : vh = C * (M + r_ * (1 + u * A)) / (h - C * M * r_))
    (hdir pdir L : Fin 3 → ℝ)
    (hL0 : ∀ i, 0 ≤ L i) (hLC : ∑ i, L i ≤ C)
    (hh_lo : ∀ i, -r_ ≤ hdir i) (hh_hi : ∀ i, hdir i ≤ M)
    (hp_lo : ∀ i, -b_ ≤ pdir i) (hp_hi : ∀ i, pdir i ≤ A)
    (PH PP Pm normSq : ℝ → ℝ) (K : ℝ → Fin 3 → ℝ)
    (hPH_cont : ContinuousOn PH (Set.Icc vl vh))
    (hK0 : ∀ v ∈ Set.Icc vl vh, ∀ i, 0 ≤ K v i)
    (hKsum : ∀ v ∈ Set.Icc vl vh,
      ∑ i, K v i ≤ ∑ i, (1 + u * pdir i + v * hdir i) * L i)
    (hPH_eq : ∀ v ∈ Set.Icc vl vh,
      PH v = h * v - ∑ i, hdir i * (L i - K v i))
    (hPP_eq : ∀ v ∈ Set.Icc vl vh,
      PP v = u * R - ∑ i, pdir i * (L i - K v i))
    (hPm0 : ∀ v ∈ Set.Icc vl vh, Pm v ≤ 0)
    (hPn : ∀ v ∈ Set.Icc vl vh, normSq v = Pm v + u * PP v + v * PH v)
    (hRlb : 0 < R - (A * C + b_ * (C * (1 + u * A + max (-r_ * vl) (M * vh)))) / u) :
    ∃ v ∈ Set.Icc vl vh,
      PH v = 0 ∧
      0 < PP v ∧
      normSq v ≤ u * PP v ∧
      R - (A * C + b_ * (C * (1 + u * A + max (-r_ * vl) (M * vh)))) / u ≤ PP v / u := by
  set q0 := 1 + u * A with hq0def
  have hq0 : 0 ≤ q0 := by positivity
  obtain ⟨hvl0, hvh0, hR_ep, hL_ep⟩ := sr_PH_endpoint_bounds h C M r_ q0 vl vh hC hM hr hq0 hden hvl hvh
  have hvlvh : vl ≤ vh := hvl0.trans hvh0
  have hK_pos_v : ∀ v ∈ Set.Icc vl vh, 0 ≤ v → ∑ i, K v i ≤ C * (q0 + M * v) := by
    intro v hv hv0
    calc ∑ i, K v i ≤ ∑ i, (1 + u * pdir i + v * hdir i) * L i := hKsum v hv
      _ ≤ ∑ i, (q0 + M * v) * L i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by nlinarith [hp_hi i, hh_hi i]) (hL0 i)
      _ = (q0 + M * v) * ∑ i, L i := (Finset.mul_sum _ _ _).symm
      _ ≤ (q0 + M * v) * C := mul_le_mul_of_nonneg_left hLC (by positivity)
      _ = C * (q0 + M * v) := mul_comm _ _
  have hK_neg_v : ∀ v ∈ Set.Icc vl vh, v ≤ 0 → ∑ i, K v i ≤ C * (q0 - r_ * v) := by
    intro v hv hv0
    calc ∑ i, K v i ≤ ∑ i, (1 + u * pdir i + v * hdir i) * L i := hKsum v hv
      _ ≤ ∑ i, (q0 - r_ * v) * L i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by nlinarith [hp_hi i, hh_lo i]) (hL0 i)
      _ = (q0 - r_ * v) * ∑ i, L i := (Finset.mul_sum _ _ _).symm
      _ ≤ (q0 - r_ * v) * C := mul_le_mul_of_nonneg_left hLC (by nlinarith)
      _ = C * (q0 - r_ * v) := mul_comm _ _
  have hPH_vh : 0 ≤ PH vh := by
    have hvh_mem : vh ∈ Set.Icc vl vh := ⟨hvlvh, le_rfl⟩
    rw [hPH_eq vh hvh_mem]
    have h1 : ∑ i, hdir i * L i ≤ M * C := by
      calc ∑ i, hdir i * L i ≤ ∑ i, M * L i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh_hi i) (hL0 i)
        _ = M * ∑ i, L i := (Finset.mul_sum _ _ _).symm
        _ ≤ M * C := mul_le_mul_of_nonneg_left hLC hM
    have h2 : -(r_ * C * (q0 + M * vh)) ≤ ∑ i, hdir i * K vh i := by
      have hK := hK_pos_v vh hvh_mem hvh0
      calc -(r_ * C * (q0 + M * vh)) = (-r_) * (C * (q0 + M * vh)) := by ring
        _ ≤ (-r_) * ∑ i, K vh i := by nlinarith
        _ = ∑ i, (-r_) * K vh i := Finset.mul_sum _ _ _
        _ ≤ ∑ i, hdir i * K vh i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh_lo i) (hK0 vh hvh_mem i)
    have hsplit : ∑ i, hdir i * (L i - K vh i) = ∑ i, hdir i * L i - ∑ i, hdir i * K vh i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hPH_vl : PH vl ≤ 0 := by
    have hvl_mem : vl ∈ Set.Icc vl vh := ⟨le_rfl, hvlvh⟩
    rw [hPH_eq vl hvl_mem]
    have h1 : -(r_ * C) ≤ ∑ i, hdir i * L i := by
      calc -(r_ * C) = (-r_) * C := by ring
        _ ≤ (-r_) * ∑ i, L i := by nlinarith
        _ = ∑ i, (-r_) * L i := Finset.mul_sum _ _ _
        _ ≤ ∑ i, hdir i * L i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh_lo i) (hL0 i)
    have h2 : ∑ i, hdir i * K vl i ≤ M * C * (q0 - r_ * vl) := by
      have hK := hK_neg_v vl hvl_mem hvl0
      calc ∑ i, hdir i * K vl i ≤ ∑ i, M * K vl i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh_hi i) (hK0 vl hvl_mem i)
        _ = M * ∑ i, K vl i := (Finset.mul_sum _ _ _).symm
        _ ≤ M * (C * (q0 - r_ * vl)) := mul_le_mul_of_nonneg_left hK hM
        _ = M * C * (q0 - r_ * vl) := by ring
    have hsplit : ∑ i, hdir i * (L i - K vl i) = ∑ i, hdir i * L i - ∑ i, hdir i * K vl i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (PH vl) (PH vh) := ⟨hPH_vl, hPH_vh⟩
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hvlvh hPH_cont h0mem
  set C1 := C * (q0 + max (-r_ * vl) (M * vh)) with hC1def
  have hKv : ∑ i, K v i ≤ C1 := by
    rcases le_total 0 v with hvpos | hvneg
    · have h1 := hK_pos_v v hv hvpos
      have h2 : M * v ≤ max (-r_ * vl) (M * vh) :=
        (mul_le_mul_of_nonneg_left hv.2 hM).trans (le_max_right _ _)
      nlinarith
    · have h1 := hK_neg_v v hv hvneg
      have h2 : -r_ * v ≤ max (-r_ * vl) (M * vh) :=
        (by nlinarith [hv.1] : -r_ * v ≤ -r_ * vl).trans (le_max_left _ _)
      nlinarith
  have hPP_lb : u * R - (A * C + b_ * C1) ≤ PP v := by
    rw [hPP_eq v hv]
    have h1 : ∑ i, pdir i * L i ≤ A * C := by
      calc ∑ i, pdir i * L i ≤ ∑ i, A * L i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp_hi i) (hL0 i)
        _ = A * ∑ i, L i := (Finset.mul_sum _ _ _).symm
        _ ≤ A * C := mul_le_mul_of_nonneg_left hLC hA
    have h2 : -(b_ * C1) ≤ ∑ i, pdir i * K v i := by
      calc -(b_ * C1) = (-b_) * C1 := by ring
        _ ≤ (-b_) * ∑ i, K v i := by nlinarith
        _ = ∑ i, (-b_) * K v i := Finset.mul_sum _ _ _
        _ ≤ ∑ i, pdir i * K v i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp_lo i) (hK0 v hv i)
    have hsplit : ∑ i, pdir i * (L i - K v i) = ∑ i, pdir i * L i - ∑ i, pdir i * K v i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hPP_div : R - (A * C + b_ * C1) / u ≤ PP v / u := by
    rw [le_div_iff₀ hu, sub_mul, div_mul_cancel₀ _ hu.ne']
    linarith
  have hPP_pos : 0 < PP v := by
    have : 0 < PP v / u := lt_of_lt_of_le hRlb hPP_div
    exact (div_pos_iff_of_pos_right hu).mp this
  have hns : normSq v ≤ u * PP v := by
    rw [hPn v hv, hv0, mul_zero, add_zero]
    linarith [hPm0 v hv]
  exact ⟨v, hv, hv0, hPP_pos, hns, hPP_div⟩

/-- From `0 < |p₀|² ≤ u P_P` and `R_lb ≤ P_P / u`, we get `√R_lb ≤ P_P / |p₀|`. -/
theorem sr_z_lower_bound (u PP normP0 Rlb : ℝ) (hu : 0 < u) (hPP : 0 < PP)
    (hnp : 0 < normP0) (hns : normP0 ^ 2 ≤ u * PP) (hR : Rlb ≤ PP / u) :
    Real.sqrt Rlb ≤ PP / normP0 := by
  rcases le_total Rlb 0 with hR0 | hR0
  · rw [Real.sqrt_eq_zero_of_nonpos hR0]; positivity
  · have h1 : Rlb ≤ (PP / normP0) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hnp)]
      have h2 : Rlb * u ≤ PP := (le_div_iff₀ hu).mp hR
      calc Rlb * normP0 ^ 2 ≤ Rlb * (u * PP) := mul_le_mul_of_nonneg_left hns hR0
        _ = (Rlb * u) * PP := by ring
        _ ≤ PP * PP := mul_le_mul_of_nonneg_right h2 hPP.le
        _ = PP ^ 2 := by ring
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, h1⟩

end BarycenterIVT

end Modular
end APSPResearch
