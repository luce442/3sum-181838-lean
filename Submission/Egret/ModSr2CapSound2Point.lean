/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound2Point of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound2Split
import Submission.Egret.ModSrContactHemi
import Submission.Egret.ModSr2CapSound3
set_option maxHeartbeats 1800000

/-!
# the cap checker CapSound2 (part 5): one spectral point (ModSr2CapSound2Point)

Reference: `cap.md` §§2–6; modeled on the contact-era
`sr_contact_cell_exists` (ModSrContactBridge).

**Real certificate of one point** (actual units; `s, e, t` the upper sides of the open-simplex
point `z`, `G = e t₀t₁t₂`, `H_* = t₁H`, `P_* = Z − aH_*` with `𝒰(H_*, P_*) = 0`):

* `Sr2CapPtReal a z` — `J ≥ 0`, Cauchy masses `μ`, first masses `m` (`β(m) > 0`), `b* > 0`,
  `C ≥ 0`, `h > 0` with `V(μ) − J²/Σ g²/μ + 𝒰(μ − m, μ − m) ≤ C G b*²` and `ω = 2β(μ)/β(m) − 1 > 0`, and
  for **every** `x ≥ 0` with `ω·x = 1` a path certificate `Sr2CapPathReal` (cap.md §3);
* `Sr2CapPathReal … x` — a sign `ε`, `u(v) = u₀ + λv`, the interval `[v₋, v₊] ∋ 0` with the
  vertex tests at `x`, positivity of `u` and `N(v)` on it, and at every `v` of it a leaf
  certificate `Sr2CapLeafReal`;
* `Sr2CapLeafReal … v` — bound (4) (`f s₁² ≤ G(R − F/u)`, `F = C·[U − γT + b₂(A + vZ_*)]_+ + γhv`),
  the angular data (5), and for both signs coefficients `W` with the corner predicate (7) and a
  dual exclusion at the tilt `θ` with `T*(v) = C·[A + vZ_* + θT]_+ − θhv`.

`sr2CS2_point`: a point with `Sr2CapPtReal` has a share placement with price `≤ a.price` (in every
Zhou placement with these sides) — the cap analog of `sr_contact_cell_exists`.
-/

/-!
## STATUS (CapSound2 agent, hand-off)

**Proved (no sorry):**
* ModSr2CapSound2Rows: `sr2CS2_rows`, the rows (8) at a generic barycenter level.
* ModSr2CapSound2Seven: `sr2CS2_seven`, (5)–(7) per contact, with `Sr2CornerReal` and `sr2CS2_m/I/b`.
* ModSr2CapSound2Cone: `sr2CS2_cone`, the second-cone contradiction (ζ, both signs, both dual routes,
  `Sr2CS2Excl`).
* ModSr2CapSound2Split: `sr2CS2_eq2` (identity behind (2)) and `sr2CS2_split` (radial split).
* ModSr2CapSound2Point (this file): `sr2CS2_point : Sr2CapPtReal a z → ∃ U, sharePrice … U a ≤ a.price`
  (cap analog of `sr_contact_cell_exists`).

**Remaining, in order:**
1. Box → real: from `CapTreeCert ax st s0 s1 s2 gs skel` (ModSr2CapCertHd) and a leaf of `walkP` at
   `z = C.zpt u`, produce `Sr2CapPtReal a z`. Sources:
   * GeomId: `sr2GI_box`, `Sr2GIBoxReal`, `sr2GI_g0_C`, `sr2GI_J_nonneg`, `sr2GI_s_smul`.
     The checker's C uses masses `μ = sr2GI_mu` with `b* = β₀(μ)`, so take `m = μ` here
     (the 𝒰(μ−m) term vanishes and ω = 1).
   * IvB: mkPath/tangent/region/angles/horizontal/tangentLine.
   * IvA: `sr2IvA_corners` → `Sr2CornerReal`, and `sr2IvA_dual_direct/inter` → `Sr2CS2Excl`.
   * Note: box values are /s1-normalized, while `Sr2CapPtReal` uses actual s, t, e, G. Convert with
     `sr2CS2_srF_scale`, `sr2CS2_M_scale` and `sr2CS2_b_scale`.
2. Radial / boosted groups (IvB `sr2IvB_boosted`, credit) are NOT covered by `Sr2CapLeafReal`.
   They need a variant leaf whose `f` comes from (9)/(10), with the credit subtracted in the dual.
3. Tree traversal: walkP + sector cover gives, for every z in the open simplex, either the ordinary
   branch or a certified group.
4. Final theorem `CapTreeCert … → no price violation`; then `sr2cb_bridge_done` and
   `sr2pl_primaryPrice_done`, following `srContact_sharePrice_le` / `srContact_incRank_le`.

**Pitfalls:**
* Use `set hY1 := TangentCone.catZero hX O` (not `have`), or TangentCone types won't match.
* Generalize the divided-loss vectors (`obtain ⟨Y1, hY1eq⟩ : ∃ Y1, Y1 = …`) before linarith.
* Avoid nlinarith on the big goals (timeouts); use linarith with explicit product facts.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Point

/-- `H_* = t₁ H`. -/
noncomputable def sr2CS2_H (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => t 1 * srHvec i

/-- `a = 𝒰(H_*, Z)/𝒰(H_*, H_*)`. -/
noncomputable def sr2CS2_a (s t : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  srUForm s t e (sr2CS2_H t) srZ / srUForm s t e (sr2CS2_H t) (sr2CS2_H t)

/-- `P_* = Z − a H_*`. -/
noncomputable def sr2CS2_P (s t : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  fun i => srZ i - sr2CS2_a s t e * sr2CS2_H t i

/-- Scaled first masses `B = β(m)/b*`. -/
noncomputable def sr2CS2_B (t m : Fin 3 → ℝ) (bs : ℝ) : Fin 3 → ℝ := fun i => srBeta t m i / bs

/-- `h_i = β_i(H_*)/B_i`. -/
noncomputable def sr2CS2_hv (t m : Fin 3 → ℝ) (bs : ℝ) : Fin 3 → ℝ :=
  fun i => srBeta t (sr2CS2_H t) i / sr2CS2_B t m bs i

/-- `p_i = ε β_i(P_*)/B_i`. -/
noncomputable def sr2CS2_pv (s t m : Fin 3 → ℝ) (e bs ε : ℝ) : Fin 3 → ℝ :=
  fun i => ε * srBeta t (sr2CS2_P s t e) i / sr2CS2_B t m bs i

/-- `N(v) = B + ε u(v) β(P_*) + v β(H_*)` (scaled second masses). -/
noncomputable def sr2CS2_N (s t m : Fin 3 → ℝ) (e bs ε u0 lam v : ℝ) : Fin 3 → ℝ :=
  fun i => sr2CS2_B t m bs i + ε * (u0 + lam * v) * srBeta t (sr2CS2_P s t e) i +
    v * srBeta t (sr2CS2_H t) i

/-- `G = e t₀ t₁ t₂`. -/
noncomputable def sr2CS2_G (t : Fin 3 → ℝ) (e : ℝ) : ℝ := e * t 0 * t 1 * t 2

/-- `h = 𝒰(H_*, H_*)/G`. -/
noncomputable def sr2CS2_h (s t : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  srUForm s t e (sr2CS2_H t) (sr2CS2_H t) / sr2CS2_G t e

/-- `R = 𝒰(P_*, P_*)/G`. -/
noncomputable def sr2CS2_R (s t : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  srUForm s t e (sr2CS2_P s t e) (sr2CS2_P s t e) / sr2CS2_G t e

/-- The leaf certificate at `v` (cap.md (4), (5), (7) and §6). -/
def Sr2CapLeafReal (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v : ℝ) : Prop :=
  ∃ (γ b2 f c U α d0 : ℝ), 0 ≤ b2 ∧ (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2) ∧
    0 < f ∧
    f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
    s 1 < 2 * sr2CS2_m s ∧ 0 < c ∧ c ≤ Real.sqrt f * sr2CS2_b s f ∧
    1 / (sr2CS2_b s f * sr2CS2_I s) ≤ U ∧ 0 ≤ α ∧ α ≤ sr2CS2_I s ^ 2 / 6 ∧
    ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerReal (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs ε u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (Cr * max 0 (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
          θ * sr2Dot (sr2CS2_hv t m bs) x) - θ * sr2CS2_h s t e * v)

/-- The path certificate at a loss direction `x` (cap.md §3). -/
def Sr2CapPathReal (s t m x : Fin 3 → ℝ) (e bs Cr : ℝ) : Prop :=
  ∃ (ε u0 lam vlo vhi M r : ℝ), (ε = 1 ∨ ε = -1) ∧ vlo ≤ 0 ∧ 0 ≤ vhi ∧ 0 ≤ M ∧ 0 ≤ r ∧
    (∀ i, sr2CS2_hv t m bs i ≤ M) ∧ (∀ i, -sr2CS2_hv t m bs i ≤ r) ∧
    sr2CS2_h s t e * vlo + Cr * (-sr2Dot (sr2CS2_hv t m bs) x +
      M * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vlo * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ≤ 0 ∧
    0 ≤ sr2CS2_h s t e * vhi - Cr * (sr2Dot (sr2CS2_hv t m bs) x +
      r * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ∧
    ∀ v ∈ Icc vlo vhi, 0 < u0 + lam * v ∧ (∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam v i) ∧
      Sr2CapLeafReal s t m x e bs Cr ε u0 lam v

/-- The sides of the open-simplex point `z`. -/
noncomputable def sr2CS2_s (z₀ z₁ z₂ : ℝ) : Fin 3 → ℝ :=
  ![fs z₀ z₁ z₂ z₀, fs z₀ z₁ z₂ z₁, fs z₀ z₁ z₂ z₂]

noncomputable def sr2CS2_e (z₀ z₁ z₂ : ℝ) : ℝ :=
  sr2CS2_s z₀ z₁ z₂ 0 + sr2CS2_s z₀ z₁ z₂ 1 + sr2CS2_s z₀ z₁ z₂ 2 - 2

noncomputable def sr2CS2_t (z₀ z₁ z₂ : ℝ) : Fin 3 → ℝ :=
  fun k => 2 * sr2CS2_s z₀ z₁ z₂ k - sr2CS2_e z₀ z₁ z₂

/-- **The real certificate of one spectral point** (cap.md §§2–6). -/
def Sr2CapPtReal (a : IncAxes) (z₀ z₁ z₂ : ℝ) : Prop :=
  0 ≤ priceJ z₀ z₁ z₂ a ∧
  ∃ (μ m : Fin 3 → ℝ) (bs Cr : ℝ), (∀ i, 0 < μ i) ∧ μ 0 + μ 1 + μ 2 = 1 ∧ (∀ i, 0 < m i) ∧
    m 0 + m 1 + m 2 = 1 ∧ (∀ i, 0 < srBeta (sr2CS2_t z₀ z₁ z₂) m i) ∧ 0 < bs ∧ 0 ≤ Cr ∧
    0 < sr2CS2_h (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) ∧
    (∀ i, srBeta (sr2CS2_t z₀ z₁ z₂) m i < 2 * srBeta (sr2CS2_t z₀ z₁ z₂) μ i) ∧
    srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ -
        (priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 /
          ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) +
        srUForm (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂)
          (fun i => μ i - m i) (fun i => μ i - m i) ≤
      Cr * sr2CS2_G (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) * bs ^ 2 ∧
    ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, (2 * srBeta (sr2CS2_t z₀ z₁ z₂) μ i / srBeta (sr2CS2_t z₀ z₁ z₂) m i - 1) * x i = 1 →
      Sr2CapPathReal (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) m x (sr2CS2_e z₀ z₁ z₂) bs Cr

theorem sr2CS2_pos_of_beta (t n : Fin 3 → ℝ) (ht0 : ∀ k, 0 < t k)
    (hb : ∀ i, 0 < srBeta t n i) : ∀ k, 0 < n k := by
  intro k
  fin_cases k
  · show 0 < n 0
    rw [← srBeta_add_pair t n (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
      (ht0 0).ne']
    exact mul_pos (ht0 0) (add_pos (hb 1) (hb 2))
  · show 0 < n 1
    rw [← srBeta_add_pair t n (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      (ht0 1).ne']
    exact mul_pos (ht0 1) (add_pos (hb 0) (hb 2))
  · show 0 < n 2
    rw [← srBeta_add_pair t n (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      (ht0 2).ne']
    exact mul_pos (ht0 2) (add_pos (hb 0) (hb 1))

theorem sr2CS2_mul_le_max {Λ C y : ℝ} (h0 : 0 ≤ Λ) (hC : Λ ≤ C) : Λ * y ≤ C * max 0 y := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right hy]; exact mul_le_mul_of_nonneg_right hC hy
  · rw [max_eq_left hy]; nlinarith

set_option maxHeartbeats 80000000 in
/-- **One spectral point** (cap.md §§2–6): with the real certificate `Sr2CapPtReal a z`, every
Zhou placement with sides `s(z)` has a share placement of price `≤ a.price`. -/
theorem sr2CS2_point (a : IncAxes) (F : ZbAxesFacts a)
    (Z : ZhouPlacement)
    (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (f₁ : dist Z.A Z.B = fs z₀ z₁ z₂ z₁) (f₂ : dist Z.A Z.C = fs z₀ z₁ z₂ z₂)
    (f₀ : dist Z.B Z.C ≤ fs z₀ z₁ z₂ z₀)
    (hcell : Sr2CapPtReal a z₀ z₁ z₂) :
    ∃ U : Z.X, capPrice Z.A Z.B Z.C U a ≤ a.price := by
  by_contra hno
  push Not at hno
  have hsf : 0 < sr2CS2_e z₀ z₁ z₂ ∧ ∀ k, 0 < sr2CS2_s z₀ z₁ z₂ k ∧ sr2CS2_s z₀ z₁ z₂ k < 1 ∧
      0 < sr2CS2_t z₀ z₁ z₂ k := sr_simplex_facts z₀ z₁ z₂ hz₀ hz₁ hz₂
  obtain ⟨hJ, μ, m, bs, Cr, hμ0, hμ1, hm0, hm1, hB0, hbs, hCr, hh0, hω, hCdef, hpath⟩ := hcell
  have hs0' : sr2CS2_s z₀ z₁ z₂ 0 = fs z₀ z₁ z₂ z₀ := rfl
  have hs1' : sr2CS2_s z₀ z₁ z₂ 1 = fs z₀ z₁ z₂ z₁ := rfl
  have hs2' : sr2CS2_s z₀ z₁ z₂ 2 = fs z₀ z₁ z₂ z₂ := rfl
  set s := sr2CS2_s z₀ z₁ z₂ with hsdef
  set e := sr2CS2_e z₀ z₁ z₂ with hedef
  set t := sr2CS2_t z₀ z₁ z₂ with htdef
  have he : e = s 0 + s 1 + s 2 - 2 := rfl
  have ht : ∀ k, t k = 2 * s k - e := fun _ => rfl
  have he0 : 0 < e := hsf.1
  have hs0 : ∀ k, 0 < s k := fun k => (hsf.2 k).1
  have hs1 : ∀ k, s k ≤ 1 := fun k => (hsf.2 k).2.1.le
  have ht0 : ∀ k, 0 < t k := fun k => (hsf.2 k).2.2
  have hΔ : 0 < fDelta z₀ z₁ z₂ := zb_fDelta_pos z₀ z₁ z₂ hz₀ hz₁ hz₂
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  have hUHH : 0 < srUForm s t e (sr2CS2_H t) (sr2CS2_H t) := by
    have h := hh0; simp only [sr2CS2_h] at h; rw [← hGdef] at h
    exact (div_pos_iff_of_pos_right hG).mp h
  have hUHP : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) = 0 := by
    have h1 : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) =
        srUForm s t e (sr2CS2_H t) srZ - sr2CS2_a s t e * srUForm s t e (sr2CS2_H t) (sr2CS2_H t) := by
      simp only [sr2CS2_P, srUForm, Fin.sum_univ_three]; ring
    rw [h1, sr2CS2_a, div_mul_cancel₀ _ hUHH.ne']; ring
  have hUPH : srUForm s t e (sr2CS2_P s t e) (sr2CS2_H t) = 0 := by
    rw [srUForm_symm]; exact hUHP
  have hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0 := by
    simp only [sr2CS2_H]; linear_combination t 1 * srHvec_sum
  have hPs_sum : sr2CS2_P s t e 0 + sr2CS2_P s t e 1 + sr2CS2_P s t e 2 = 0 := by
    simp only [sr2CS2_P]; linear_combination srZ_sum - sr2CS2_a s t e * hHs_sum
  -- 1. First barycenter `O` and identity (2).
  have hX := zb_catZero Z.X
  obtain ⟨O, hO_min, _⟩ := modCat0_barycenter_done (X := Z.X) (k := 3) (zbSites Z) m hm0 (by norm_num)
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O
  set v : Fin 3 → TangentCone hX O := fun k => TangentCone.log hX O (zbSites Z k)
  obtain ⟨H1, hH1⟩ := zt_logPrices Z.Q hX O
  have hs_eq : ({zbSites Z 0, zbSites Z 1, zbSites Z 2} : Finset Z.X) = {Z.A, Z.B, Z.C} := by
    ext x; simp only [zbSites, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; tauto
  have hdiagZ : Z.Q.diagonal {zbSites Z 0, zbSites Z 1, zbSites Z 2} ≤ 1 := by
    rw [hs_eq]; exact Z.norm
  have hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1 := by
    have h1 := hH1 (zbSites Z); rw [zt_image_fin3, zt_image_fin3] at h1; exact h1.trans hdiagZ
  set r : Fin 3 → ℝ := fun k => dist O (zbSites Z k)
  set d : Fin 3 → ℝ := ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)]
  have hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2 := by
    refine ⟨(TangentCone.dist_log_le hX O _ _).trans ?_,
            (TangentCone.dist_log_le hX O _ _).trans ?_,
            (TangentCone.dist_log_le hX O _ _).trans ?_⟩
    · rw [hs0']; simp only [zbSites, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; rw [dist_comm]; exact f₀
    · rw [hs1']; simp only [zbSites, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; exact f₁.le
    · rw [hs2']; simp only [zbSites, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons]; exact f₂.le
  have hY_nonneg := sr_barycenter_divLoss_nonneg hX Z.Q (zbSites Z) hdiagZ O m hm0 hm1 hO_min s t e
    rfl he0 hs0 hs1 ht ht0 hB0 hd_le_s
  obtain ⟨Y1, hY1eq⟩ : ∃ Y1 : Fin 3 → ℝ,
      Y1 = fun k => srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := ⟨_, rfl⟩
  have hY1nn : ∀ k, 0 ≤ Y1 k := fun k => by rw [hY1eq]; exact hY_nonneg.2.2 k
  have heq2 : ∑ i : Fin 3, μ i * r i ^ 2 = srV s t e μ +
      srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) -
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) * Y1 k := by
    rw [hY1eq]
    exact sr2CS2_eq2 s t μ m r d e he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne' (ht0 2).ne'
      hμ1 hm1
  have hJ_eq : priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂ =
      a.price - (0 * s 0 + ((a.w : ℝ) - a.p) * s 1 + ((a.l : ℝ) - a.q) * s 2) := by
    rw [hs0', hs1', hs2']; unfold priceJ; simp only [fs]; field_simp [hΔ.ne']
  have hlin : priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂ <
      (a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2 := by
    have hlt := hno O; unfold capPrice at hlt
    have hr0 : r 0 = dist O Z.A := rfl
    have hr1 : r 1 = dist O Z.C := rfl
    have hr2 : r 2 = dist O Z.B := rfl
    rw [hJ_eq, hr0, hr1, hr2, hs1', hs2', ← f₁, ← f₂]; linarith
  have hcs : ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 ≤
      ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) *
        (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) := by
    have hdiff : ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) *
          (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) -
          ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 =
        ((a.t : ℝ) * r 1 * μ 1 - (a.q : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 1) +
        ((a.t : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 2) +
        ((a.q : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 1 * μ 1) ^ 2 / (μ 1 * μ 2) := by
      field_simp [(hμ0 0).ne', (hμ0 1).ne', (hμ0 2).ne']; ring
    have : 0 ≤ ((a.t : ℝ) * r 1 * μ 1 - (a.q : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 1) +
        ((a.t : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 2) +
        ((a.q : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 1 * μ 1) ^ 2 / (μ 1 * μ 2) := by
      have := mul_pos (hμ0 0) (hμ0 1); have := mul_pos (hμ0 0) (hμ0 2)
      have := mul_pos (hμ0 1) (hμ0 2); positivity
    linarith
  have hden_pos : 0 < (a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2 := by
    have hp_pos : (0 : ℝ) < a.p := by
      simp only [IncAxes.p]; push_cast; linarith [F.d_pos, F.d_lt_m]
    linarith [div_nonneg (sq_nonneg (a.t : ℝ)) (hμ0 0).le, div_nonneg (sq_nonneg (a.q : ℝ)) (hμ0 1).le,
      div_pos (sq_pos_of_pos hp_pos) (hμ0 2)]
  have hJsq : (priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 /
      ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) ≤
      ∑ i : Fin 3, μ i * r i ^ 2 := by
    have hsq_lt : (priceJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 <
        ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 := by
      nlinarith only [div_nonneg hJ hΔ.le, hlin]
    rw [div_le_iff₀ hden_pos, Fin.sum_univ_three]; linarith
  -- `Λ = ω·L ≤ C`
  set Lc : Fin 3 → ℝ := fun k => srBeta t m k * Y1 k / (G * bs ^ 2) with hLcdef
  have hLc0 : ∀ k, 0 ≤ Lc k := fun k => div_nonneg (mul_nonneg (hB0 k).le (hY1nn k)) hGb.le
  have hωp : ∀ k, 0 < 2 * srBeta t μ k / srBeta t m k - 1 := fun k => by
    rw [sub_pos, one_lt_div (hB0 k)]; exact hω k
  set Λ := ∑ k, (2 * srBeta t μ k / srBeta t m k - 1) * Lc k with hΛdef
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun k _ => mul_nonneg (hωp k).le (hLc0 k)
  have hΛ_eq : Λ * (G * bs ^ 2) =
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) * Y1 k := by
    have hb0 := (hB0 0).ne'; have hb1 := (hB0 1).ne'; have hb2 := (hB0 2).ne'
    simp only [hΛdef, hLcdef, Fin.sum_univ_three]
    field_simp
  have hΛC : Λ ≤ Cr := by
    have h1 : Λ * (G * bs ^ 2) ≤ Cr * (G * bs ^ 2) := by
      rw [hΛ_eq]; linarith
    exact le_of_mul_le_mul_right h1 hGb
  -- the loss direction `x`
  obtain ⟨x, hx0, hxω, hxL⟩ : ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
      ∑ i, (2 * srBeta t μ i / srBeta t m i - 1) * x i = 1 ∧ ∀ i, Λ * x i = Lc i := by
    by_cases hΛp : 0 < Λ
    · refine ⟨fun i => Lc i / Λ, fun i => div_nonneg (hLc0 i) hΛp.le, ?_,
        fun i => by field_simp⟩
      have : ∑ i, (2 * srBeta t μ i / srBeta t m i - 1) * (Lc i / Λ) = Λ / Λ := by
        rw [hΛdef, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact div_self hΛp.ne'
    · have hΛz : Λ = 0 := le_antisymm (not_lt.mp hΛp) hΛ0
      have hsum := hΛz; rw [hΛdef, Fin.sum_univ_three] at hsum
      have t0 := mul_nonneg (hωp 0).le (hLc0 0); have t1 := mul_nonneg (hωp 1).le (hLc0 1)
      have t2 := mul_nonneg (hωp 2).le (hLc0 2)
      have hL : ∀ i, Lc i = 0 := by
        intro i
        have hi : (2 * srBeta t μ i / srBeta t m i - 1) * Lc i = 0 := by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        rcases mul_eq_zero.mp hi with h | h
        · exact absurd h (hωp i).ne'
        · exact h
      refine ⟨fun i => if i = 0 then 1 / (2 * srBeta t μ 0 / srBeta t m 0 - 1) else 0,
        fun i => ?_, ?_, fun i => by rw [hL i, hΛz, zero_mul]⟩
      · dsimp only
        split_ifs
        · exact (one_div_pos.mpr (hωp 0)).le
        · exact le_rfl
      · dsimp only
        rw [Fin.sum_univ_three, if_pos rfl, if_neg (show (1 : Fin 3) ≠ 0 by decide),
          if_neg (show (2 : Fin 3) ≠ 0 by decide), mul_zero, mul_zero, add_zero, add_zero]
        exact mul_one_div_cancel (hωp 0).ne'
  -- 2. The path at `x`.
  obtain ⟨ε, u0, lam, vlo, vhi, M, r_, hε, hvlo, hvhi, hM0, hr0, hM, hr, htlo, hthi, hIcc⟩ :=
    hpath x hx0 hxω
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let n_fam : ℝ → Fin 3 → ℝ := fun val k =>
    m k + bs * (ε * (u0 + lam * val) * sr2CS2_P s t e k + val * sr2CS2_H t k)
  have hn_sum : ∀ val, n_fam val 0 + n_fam val 1 + n_fam val 2 = 1 := fun val => by
    simp only [n_fam]
    linear_combination hm1 + bs * ε * (u0 + lam * val) * hPs_sum + bs * val * hHs_sum
  have hβn : ∀ val k, srBeta t (n_fam val) k = bs * sr2CS2_N s t m e bs ε u0 lam val k := by
    intro val k
    have := hbs.ne'; have := (ht0 0).ne'; have := (ht0 1).ne'; have := (ht0 2).ne'
    simp only [sr2CS2_N, sr2CS2_B, srBeta, n_fam]; field_simp; ring
  have hNb : ∀ val ∈ Icc vlo vhi, ∀ k, 0 < srBeta t (n_fam val) k := fun val hv k => by
    rw [hβn]; exact mul_pos hbs ((hIcc val hv).2.1 k)
  have hn_pos : ∀ val ∈ Icc vlo vhi, ∀ k, 0 < n_fam val k := fun val hv =>
    sr2CS2_pos_of_beta t _ ht0 (hNb val hv)
  let p0_fam : ℝ → TangentCone hX O := fun val =>
    if hv : val ∈ Icc vlo vhi then
      (sr_cat0_barycenter hY1 (by norm_num) v (n_fam val) (hn_pos val hv)).choose
    else T1.vertex
  have hp0_min : ∀ val ∈ Icc vlo vhi, ∀ y : TangentCone hX O,
      ∑ k, n_fam val k * dist (p0_fam val) (v k) ^ 2 ≤ ∑ k, n_fam val k * dist y (v k) ^ 2 := by
    intro val hv y
    simp only [p0_fam, dite_cond_eq_true (eq_true hv)]
    exact (sr_cat0_barycenter hY1 (by norm_num) v (n_fam val) (hn_pos val hv)).choose_spec.1 y
  have hp0_cont : ContinuousOn p0_fam (Icc vlo vhi) :=
    sr_barycenter_continuousOn hY1 v n_fam p0_fam (Icc vlo vhi)
      (fun k => by simp only [n_fam]; fun_prop)
      (fun val hv k => (hn_pos val hv k).le)
      (fun val _ => by simpa [Fin.sum_univ_three] using hn_sum val) hp0_min
  let P_vec : ℝ → Fin 3 → ℝ := fun val k => T1.pairing (p0_fam val) (v k)
  let PH : ℝ → ℝ := fun val => ∑ k, sr2CS2_H t k * P_vec val k
  let PP : ℝ → ℝ := fun val => ∑ k, sr2CS2_P s t e k * P_vec val k
  let Pm : ℝ → ℝ := fun val => ∑ k, m k * P_vec val k
  let nsq : ℝ → ℝ := fun val => T1.normSq (p0_fam val)
  let d'_fam : ℝ → Fin 3 → ℝ := fun val =>
    ![dist (TangentCone.log hY1 (p0_fam val) (v 1)) (TangentCone.log hY1 (p0_fam val) (v 2)),
      dist (TangentCone.log hY1 (p0_fam val) (v 0)) (TangentCone.log hY1 (p0_fam val) (v 2)),
      dist (TangentCone.log hY1 (p0_fam val) (v 0)) (TangentCone.log hY1 (p0_fam val) (v 1))]
  let Y2 : ℝ → Fin 3 → ℝ := fun val => sr2CS2_level_Y hY1 v (p0_fam val) s t (n_fam val) e
  let Kc : ℝ → Fin 3 → ℝ := fun val k => srBeta t m k * Y2 val k / (G * bs ^ 2)
  have hPH_cont : ContinuousOn PH (Icc vlo vhi) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
    unfold P_vec ConeData.pairing ConeData.normSq
    exact ((((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hp0_cont)).pow 2).add
      continuousOn_const).sub ((continuous_dist.comp_continuousOn
        (hp0_cont.prodMk continuousOn_const)).pow 2)).div_const 2
  have hhr' : ∀ val k, dist (p0_fam val) (v k) ^ 2 = r k ^ 2 - 2 * P_vec val k + nsq val :=
    fun val k => by
      have h := T1.dist_sq (p0_fam val) (v k)
      rw [TangentCone.normSq_log] at h; dsimp only [P_vec, nsq, r]; linarith
  have hPn_eq : ∀ val ∈ Icc vlo vhi, nsq val =
      Pm val + bs * (ε * (u0 + lam * val) * PP val + val * PH val) := fun val hv => by
    have hrad := sr_radial_stationarity T1 v (n_fam val)
      (by simpa [Fin.sum_univ_three] using hn_sum val) (p0_fam val) (hp0_min val hv)
    have hcomm : ∑ k, n_fam val k * T1.pairing (v k) (p0_fam val) =
        ∑ k, n_fam val k * P_vec val k :=
      Finset.sum_congr rfl fun k _ => by rw [T1.pairing_comm]
    have hsplit : ∑ k, n_fam val k * P_vec val k =
        Pm val + bs * (ε * (u0 + lam * val) * PP val + val * PH val) := by
      simp only [n_fam, Pm, PP, PH, Fin.sum_univ_three]; ring
    linarith
  have hPm0 : ∀ val ∈ Icc vlo vhi, Pm val ≤ 0 := fun val _ =>
    zb_wpairing_cone hX O (zbSites Z) m (fun k => (hm0 k).le) hO_min (p0_fam val)
  have hY2nn : ∀ val ∈ Icc vlo vhi, ∀ k, 0 ≤ Y2 val k := fun val hv k => by
    have hnn := sr_barycenter_divLoss_nonneg hY1 H1 v hdiag1 (p0_fam val) (n_fam val)
      (hn_pos val hv) (hn_sum val) (hp0_min val hv) s t e he he0 hs0 hs1 ht ht0
      (hNb val hv) ⟨(TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.1,
        (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.1,
        (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.2⟩
    exact hnn.2.2 k
  have hKc0 : ∀ val ∈ Icc vlo vhi, ∀ k, 0 ≤ Kc val k := fun val hv k =>
    div_nonneg (mul_nonneg (hB0 k).le (hY2nn val hv k)) hGb.le
  have hKraw : ∀ val ∈ Icc vlo vhi,
      ∑ k, srBeta t m k * Y2 val k ≤ ∑ k, srBeta t (n_fam val) k * Y1 k := by
    intro val hv
    have hPn_v : ∑ k, n_fam val k * P_vec val k = nsq val := by
      have := hPn_eq val hv; simp only [n_fam, Pm, PP, PH, Fin.sum_univ_three] at this ⊢; linarith
    have := sr_secondBary_sumK_le s t m (n_fam val) r (fun a => dist (p0_fam val) (v a)) d
      (d'_fam val) e (P_vec val) (nsq val) he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne'
      (ht0 2).ne' hm1 (hn_sum val) (hhr' val) hPn_v (hPm0 val hv)
    rw [hY1eq]; exact this
  have hKcs : ∀ val ∈ Icc vlo vhi, Kc val 0 + Kc val 1 + Kc val 2 ≤
      Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) := by
    intro val hv
    have h1 := div_le_div_of_nonneg_right (hKraw val hv) hGb.le
    have hL : ∑ k, srBeta t m k * Y2 val k / (G * bs ^ 2) = Kc val 0 + Kc val 1 + Kc val 2 := by
      rw [← Finset.sum_div, Fin.sum_univ_three]; simp only [Kc]; ring
    have hR : (∑ k, srBeta t (n_fam val) k * Y1 k) / (G * bs ^ 2) =
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) := by
      have e1 : Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) =
          ∑ k, (1 + (u0 + lam * val) * sr2CS2_pv s t m e bs ε k + val * sr2CS2_hv t m bs k) *
            (Λ * x k) := by
        simp only [sr2Dot, Fin.sum_univ_three]; ring
      rw [e1]; simp only [hxL, hLcdef, Finset.sum_div, hβn]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (hB0 k).ne'; have := hbs.ne'; have := hG.ne'
      simp only [sr2CS2_N, sr2CS2_pv, sr2CS2_hv, sr2CS2_B]; field_simp
    rw [← hL, ← hR]; rwa [Finset.sum_div] at h1
  -- identities for `P_{H*}` and `P_{P*}`
  have hPq : ∀ val (q : Fin 3 → ℝ), q 0 + q 1 + q 2 = 0 →
      ∑ k, q k * P_vec val k = bs * (ε * (u0 + lam * val) * srUForm s t e q (sr2CS2_P s t e) +
        val * srUForm s t e q (sr2CS2_H t)) - ∑ k, srBeta t q k * (Y1 k - Y2 val k) := by
    intro val q hq
    have hpq := sr_secondBary_Pq s t m (n_fam val) r (fun a => dist (p0_fam val) (v a)) d
      (d'_fam val) q e (P_vec val) (nsq val) he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne'
      (ht0 2).ne' hm1 (hn_sum val) hq (hhr' val)
    have hδ : srUForm s t e q (fun i => n_fam val i - m i) =
        bs * (ε * (u0 + lam * val) * srUForm s t e q (sr2CS2_P s t e) +
          val * srUForm s t e q (sr2CS2_H t)) := by
      simp only [srUForm, n_fam, Fin.sum_univ_three]; ring
    rw [hY1eq, ← hδ]; exact hpq
  have hPH : ∀ val, PH val / (G * bs) = sr2CS2_h s t e * val -
      (sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) (Kc val)) := by
    intro val
    have h1 := hPq val (sr2CS2_H t) hHs_sum
    simp only [PH] at h1 ⊢
    rw [h1, hUHP]
    have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
    have := hG.ne'
    simp only [sr2Dot, hxL, hLcdef, Kc, sr2CS2_hv, sr2CS2_B, sr2CS2_h, Fin.sum_univ_three, ← hGdef]
    field_simp; ring
  have hPP : ∀ val, ε * PP val / (G * bs) = (u0 + lam * val) * sr2CS2_R s t e -
      (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
        sr2Dot (sr2CS2_pv s t m e bs ε) (Kc val)) := by
    intro val
    have h1 := hPq val (sr2CS2_P s t e) hPs_sum
    simp only [PP] at h1 ⊢
    rw [h1, hUPH]
    have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
    have := hG.ne'
    simp only [sr2Dot, hxL, hLcdef, Kc, sr2CS2_pv, sr2CS2_B, sr2CS2_R, Fin.sum_univ_three, ← hGdef]
    rcases hε with rfl | rfl <;> (field_simp; ring)
  -- 3. The zero of `φ = P_{H*}/(G b*)` on `[v₋, v₊]`.
  have hφc : ContinuousOn (fun val => sr2CS2_h s t e * val -
      (sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) (Kc val)))
      (Icc vlo vhi) :=
    (hPH_cont.div_const (G * bs)).congr fun val _ => (hPH val).symm
  obtain ⟨vs, hvs, hφ0⟩ := sr2Perp_zero (by linarith) hφc
    (sr2Perp_minus _ x _ _ vlo Λ Cr M _ _ hh0.le hvlo (hKc0 vlo ⟨le_rfl, by linarith⟩)
      (hKcs vlo ⟨le_rfl, by linarith⟩) hM0 hM hΛ0 hΛC htlo)
    (sr2Perp_plus _ x _ _ vhi Λ Cr r_ _ _ hh0.le hvhi (hKc0 vhi ⟨by linarith, le_rfl⟩)
      (hKcs vhi ⟨by linarith, le_rfl⟩) hr0 hr hΛ0 hΛC hthi)
  obtain ⟨hu, -, hleaf⟩ := hIcc vs hvs
  obtain ⟨γ, b2, f, c, U, α, d0, hb2, hb2i, hf0, hfdef, hm, hc, hcb, hU, hα0, hα, hsgn⟩ := hleaf
  have hPH0 : PH vs = 0 := by
    have h := hPH vs; rw [hφ0] at h
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h (by positivity)
  have hQ := sr2Bound4_Q (sr2CS2_pv s t m e bs ε) (sr2CS2_hv t m bs) x (Kc vs) (u0 + lam * vs)
    (sr2CS2_R s t e) (sr2CS2_h s t e) vs γ b2 Λ Cr _ _ (ε * PP vs / (G * bs)) (hKc0 vs hvs)
    (hKcs vs hvs) hΛ0 hΛC hb2 hb2i (by linarith) (hPP vs)
  set Fv := Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
      b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
      γ * sr2CS2_h s t e * vs with hFv
  have hRF : 0 < (u0 + lam * vs) * sr2CS2_R s t e - Fv := by
    have h1 : 0 < sr2CS2_R s t e - Fv / (u0 + lam * vs) := by
      have : 0 < f * s 1 ^ 2 := mul_pos hf0 (pow_pos (hs0 1) 2)
      try rw [← hGdef] at hfdef
      by_contra hc'; push Not at hc'; nlinarith only [hfdef, this, hG, hc']
    have h2 : (u0 + lam * vs) * sr2CS2_R s t e - Fv =
        (u0 + lam * vs) * (sr2CS2_R s t e - Fv / (u0 + lam * vs)) := by
      field_simp
    rw [h2]; exact mul_pos hu h1
  have hnp0 : 0 < dist T1.vertex (p0_fam vs) := by
    by_contra hle
    have h0 : p0_fam vs = T1.vertex :=
      (dist_eq_zero.mp (le_antisymm (not_lt.mp hle) dist_nonneg)).symm
    have hP0 : ∀ k, P_vec vs k = 0 := fun k => by
      simp only [P_vec]; rw [h0]; unfold ConeData.pairing ConeData.normSq; simp [dist_self]
    have : PP vs = 0 := by simp [PP, hP0]
    rw [this, mul_zero, zero_div] at hQ
    linarith
  have hnsq : nsq vs = dist T1.vertex (p0_fam vs) ^ 2 := rfl
  have hPn2 : 0 < nsq vs := by rw [hnsq]; positivity
  have hP : nsq vs ≤ bs * (ε * (u0 + lam * vs) * PP vs) := by
    rw [hPn_eq vs hvs, hPH0, mul_zero, add_zero]; linarith [hPm0 vs hvs]
  have hfb := sr2Bound4_z (pp := PP vs) (Pn2 := nsq vs) (R := sr2CS2_R s t e) (F := Fv) hPn2 hbs
    hu hG (hs0 1) hε hP
    hQ
    (by rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (hs0 1) 2)]; try rw [← hGdef] at hfdef
        linarith)
    hf0
  set np0 := dist T1.vertex (p0_fam vs) with hnp0def
  set z := PP vs / np0 with hzdef
  have hfz : f * s 1 ^ 2 ≤ z ^ 2 := by
    rw [hzdef, div_pow, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (mul_pos (pow_pos (hs0 1) 2) hPn2), hnsq] at hfb; linarith
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0] at hfz; nlinarith only [hfz, mul_pos hf0 (pow_pos (hs0 1) 2)]
  -- 4. Radial split and the second cone.
  obtain ⟨up, um, hop, hu1, hpar, hpair⟩ := sr2CS2_split hX O v (p0_fam vs) hnp0
  have hH0' : P_vec vs 0 - 2 * P_vec vs 1 + P_vec vs 2 = 0 := by
    have h := hPH0
    simp only [PH, sr2CS2_H, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    have ht1 := (ht0 1).ne'
    have : t 1 * (P_vec vs 0 - 2 * P_vec vs 1 + P_vec vs 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ht1
    · exact h'
  have hP_eq : PP vs = P_vec vs 2 - P_vec vs 0 := by
    simp only [PP, sr2CS2_P, sr2CS2_H, srZ, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (sr2CS2_a s t e * t 1 / 2) * hH0'
  have hcoord : (TangentCone.coneData hY1 (p0_fam vs)).pairing up
        (TangentCone.log hY1 (p0_fam vs) (v 0)) -
      (TangentCone.coneData hY1 (p0_fam vs)).pairing up (TangentCone.log hY1 (p0_fam vs) (v 1)) =
        -z / 2 ∧
      (TangentCone.coneData hY1 (p0_fam vs)).pairing up (TangentCone.log hY1 (p0_fam vs) (v 2)) -
      (TangentCone.coneData hY1 (p0_fam vs)).pairing up (TangentCone.log hY1 (p0_fam vs) (v 1)) =
        z / 2 := by
    rw [hpair 0, hpair 1, hpair 2]
    have e0 : T1.pairing (p0_fam vs) (v 0) = P_vec vs 0 := rfl
    have e1 : T1.pairing (p0_fam vs) (v 1) = P_vec vs 1 := rfl
    have e2 : T1.pairing (p0_fam vs) (v 2) = P_vec vs 2 := rfl
    rw [e0, e1, e2, hzdef, hP_eq, div_sub_div_same, div_sub_div_same]
    constructor
    · rw [show P_vec vs 0 - np0 ^ 2 - (P_vec vs 1 - np0 ^ 2) = -(P_vec vs 2 - P_vec vs 0) / 2 by
        linarith]; ring
    · rw [show P_vec vs 2 - np0 ^ 2 - (P_vec vs 1 - np0 ^ 2) = (P_vec vs 2 - P_vec vs 0) / 2 by
        linarith]; ring
  have hd'_le : dist (TangentCone.log hY1 (p0_fam vs) (v 1)) (TangentCone.log hY1 (p0_fam vs) (v 2))
        ≤ s 0 ∧
      dist (TangentCone.log hY1 (p0_fam vs) (v 0)) (TangentCone.log hY1 (p0_fam vs) (v 2)) ≤ s 1 ∧
      dist (TangentCone.log hY1 (p0_fam vs) (v 0)) (TangentCone.log hY1 (p0_fam vs) (v 1)) ≤ s 2 :=
    ⟨(TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.1,
     (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.1,
     (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.2⟩
  -- the tilted masses and the cost bound
  let n2 : ℝ → Fin 3 → ℝ := fun θ k => m k + bs * θ * sr2CS2_H t k
  have hβn2 : ∀ θ k, srBeta t (n2 θ) k = bs * (sr2CS2_B t m bs k + θ * srBeta t (sr2CS2_H t) k) := by
    intro θ k
    have := hbs.ne'; have := (ht0 0).ne'; have := (ht0 1).ne'; have := (ht0 2).ne'
    simp only [sr2CS2_B, srBeta, n2]; field_simp; ring
  have hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v (p0_fam vs) s t (n_fam vs) e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 *
          (Cr * max 0 (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
            vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
            θ * sr2Dot (sr2CS2_hv t m bs) x) - θ * sr2CS2_h s t e * vs) := by
    intro θ hβ
    refine ⟨sr2CS2_pos_of_beta t _ ht0 hβ, by
      simp only [n2]; linear_combination hm1 + bs * θ * hHs_sum, ?_⟩
    have hGe : e * t 0 * t 1 * t 2 = G := rfl
    rw [hGe]
    have hid : ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v (p0_fam vs) s t (n_fam vs) e k =
        G * bs ^ 2 * (Kc vs 0 + Kc vs 1 + Kc vs 2 + θ * sr2Dot (sr2CS2_hv t m bs) (Kc vs)) := by
      have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
      have := hG.ne'
      simp only [hβn2, Kc, Y2, sr2Dot, sr2CS2_hv, sr2CS2_B, Fin.sum_univ_three]
      field_simp; ring
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_ hGb.le
    have hz' : sr2Dot (sr2CS2_hv t m bs) (Kc vs) =
        Λ * sr2Dot (sr2CS2_hv t m bs) x - sr2CS2_h s t e * vs := by
      have : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) = Λ * sr2Dot (sr2CS2_hv t m bs) x := by
        simp only [sr2Dot]; ring
      linarith
    rw [hz']
    have hmx := sr2CS2_mul_le_max (y := x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
            vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
            θ * sr2Dot (sr2CS2_hv t m bs) x) hΛ0 hΛC
    have hk := hKcs vs hvs
    linarith
  have hsgn' : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerReal (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t (n_fam vs) i / bs) (fun i => srBeta t (n2 θ) i / bs)
        (Cr * max 0 (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
          θ * sr2Dot (sr2CS2_hv t m bs) x) - θ * sr2CS2_h s t e * vs) := by
    intro plus
    obtain ⟨W, θ, hW1, hcor, hpos, hex⟩ := hsgn plus
    refine ⟨W, θ, hW1, hcor, fun k => by rw [hβn2]; exact mul_pos hbs (hpos k), ?_⟩
    have e1 : (fun i => srBeta t (n_fam vs) i / bs) = sr2CS2_N s t m e bs ε u0 lam vs :=
      funext fun i => by rw [hβn]; field_simp
    have e2 : (fun i => srBeta t (n2 θ) i / bs) =
        fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a :=
      funext fun i => by rw [hβn2]; field_simp
    rw [e1, e2]; exact hex
  rcases lt_or_gt_of_ne hz0 with hzn | hzp
  · -- `z < 0`: use the opposite unit vector
    have hpm : ∀ k, (TangentCone.coneData hY1 (p0_fam vs)).pairing um
        (TangentCone.log hY1 (p0_fam vs) (v k)) =
        -(TangentCone.coneData hY1 (p0_fam vs)).pairing up (TangentCone.log hY1 (p0_fam vs) (v k)) :=
      fun k => by have := hpar k; unfold ConeData.Parallel at this; linarith
    exact sr2CS2_cone hY1 H1 v hdiag1 (p0_fam vs) (n_fam vs) (hn_pos vs hvs) (hn_sum vs)
      (hp0_min vs hvs) um up hop.symm (by rw [← hop.1]; exact hu1) (fun k => (hpar k).symm) (-z)
      (by linarith)
      (by rw [hpm 0, hpm 1, hpm 2]; constructor <;> linarith [hcoord.1, hcoord.2])
      s t e he he0 hs0 hs1 ht ht0 (hNb vs hvs) hd'_le bs hbs n2 _ hn2 false ((s 0 - s 2) / s 1) c U α d0 f
      rfl hf0.le (by rw [neg_sq]; exact hfz) hm hc hcb hU hα0 hα hsgn'
  · exact sr2CS2_cone hY1 H1 v hdiag1 (p0_fam vs) (n_fam vs) (hn_pos vs hvs) (hn_sum vs)
      (hp0_min vs hvs) up um hop hu1 hpar z hzp hcoord
      s t e he he0 hs0 hs1 ht ht0 (hNb vs hvs) hd'_le bs hbs n2 _ hn2 false ((s 0 - s 2) / s 1) c U α d0 f
      rfl hf0.le hfz hm hc hcb hU hα0 hα hsgn'

end Sr2CS2Point

end Modular
end APSPResearch
