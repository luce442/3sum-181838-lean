/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapFinalOrd of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapFinal
import Submission.Egret.ModSr2CapGeomIdC
set_option maxHeartbeats 1800000

/-!
# the cap checker cap final (part 4): the `ord` leaves (ModSr2CapFinalOrd)

cap.md §2: "The ordinary test `C₀ ≤ 0` at the `μ`-barycenter suffices." An `ord` leaf of the
walk checks `slack ≥ 0` coefficientwise on its cone (`ordinaryAt`), i.e. by `sr2GI_g0_C`
`V(μ) − J²/Q ≤ 0` with the Cauchy masses `μ = sr2GI_mu t τ`.

* `sr2CF_ord_C0`: `ordinaryAt gs C` ⇒ `V(μ) − J²/Q ≤ 0` at every positive `z = C.zpt u`.
* `sr2CF_cs`: weighted Cauchy–Schwarz, `Σ gᵢrᵢ ≤ J` from `Q·Σ μᵢrᵢ² ≤ J²`.
* `sr2CF_ptOK_of_C0`: `J ≥ 0` and `V(μ) − J²/Q ≤ 0` ⇒ `Sr2CFPtOK a z` (first barycenter, chord
  (B.1)–(B.3) through `zbVarianceAlg_done`, `zb_share_at_O`).
* `sr2CF_ord_good`: the `ord` half of `Sr2CFLeafOK` from `CapTreeCert`, `Sr2GIAxes ax a` and
  `a.Valid`.
-/

namespace APSPResearch
namespace Modular

open Classical Sr2Cap

section Sr2CFOrdSec

/-- `ordinaryAt` exposes the slack form of group 0. -/
theorem sr2CF_ord_slack (gs : List (ℕ × List FT)) (C : Cone3) (h : ordinaryAt gs C = true) :
    ∃ d x slack rest, gs = (d, [x, slack]) :: rest ∧ nonnegAt slack d C = true := by
  unfold ordinaryAt at h
  split at h
  · exact ⟨_, _, _, _, rfl, h⟩
  · simp at h

/-- The denominator of group 0 at a positive point. -/
theorem sr2CF_den_pos {ax : Axes} {τ0 τ1 τ2 : ℤ} (a : IncAxes) (hax : Sr2GIAxes ax a)
    (ha : a.Valid) (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) (z : ℕ → ℝ) (hz0 : 0 < z 0)
    (hz1 : 0 < z 1) (hz2 : 0 < z 2) : 0 < (sr2GI_fg ax τ0 τ1 τ2 0 0).eval z := by
  have A := sr2GI_at z hz0 hz1 hz2
  set gz : Fin 3 → ℝ :=
    ![((ax.r + ax.m - ax.d : ℤ) : ℝ), ((ax.r + ax.d : ℤ) : ℝ), ((ax.m : ℤ) : ℝ)] with hgzdef
  have hden : (sr2GI_fg ax τ0 τ1 τ2 0 0).eval z =
      sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz *
        (sr2GI_tau τ0 τ1 τ2 0 ^ 2 * (sr2GI_E z * (sr2GI_T z 0 * sr2GI_T z 1 * sr2GI_T z 2))) := by
    show (Sr2Cap.fSlackDen ax τ0 τ1 τ2).1.eval z = _
    simp only [Sr2Cap.fSlackDen]
    sr2GI_ev
    simp only [sr2GI_Gf, sr2GI_mass, sr2GI_tau, gz, Fin.isValue,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  rw [hden]
  obtain ⟨hc, hl, hw, hr, hm, hd, hp⟩ := hax
  have F := zb_axes_facts a ha
  have hrr : (ax.r : ℝ) = a.r * ax.c := by rw [hr]; field_simp
  have hmm : (ax.m : ℝ) = a.m * ax.c := by rw [hm]; field_simp
  have hdd : (ax.d : ℝ) = a.d * ax.c := by rw [hd]; field_simp
  have hg0 : 0 < gz 0 := by
    simp only [gz, Matrix.cons_val_zero]; push_cast; rw [hrr, hmm, hdd]
    have := F.r_pos; have := F.d_pos; have := F.d_lt_m
    have : (0 : ℝ) < ((a.r : ℝ) + a.m - a.d) * ax.c := mul_pos (by linarith) hc
    linarith
  have hg1 : 0 < gz 1 := by
    simp only [gz, Matrix.cons_val_one, Matrix.head_cons]; push_cast; rw [hrr, hdd]
    have := F.r_pos; have := F.d_pos
    have : (0 : ℝ) < ((a.r : ℝ) + a.d) * ax.c := mul_pos (by linarith) hc
    linarith
  have hg2 : 0 < gz 2 := by
    simp only [gz, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; rw [hmm]
    have := F.d_lt_m; have := F.d_pos
    exact mul_pos (by linarith) hc
  have hT0 := A.Tpos 0; have hT1 := A.Tpos 1; have hT2 := A.Tpos 2
  have hE := A.Epos
  have hm0 := sr2GI_mass_pos hτ 0; have hm1 := sr2GI_mass_pos hτ 1
  have hm2 := sr2GI_mass_pos hτ 2
  have ht0 := hτ 0
  have hGf : 0 < sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz := by
    unfold sr2GI_Gf; positivity
  positivity

/-- The weights `g = (t, q, p)` of valid axes are positive. -/
theorem sr2CF_g_pos (a : IncAxes) (ha : a.Valid) (k : Fin 3) : 0 < sr2GI_g a k := by
  have F := zb_axes_facts a ha
  have h1 := F.r_pos; have h2 := F.d_lt_m; have h3 := F.d_pos
  fin_cases k <;>
    simp only [sr2GI_g, IncAxes.t, IncAxes.q, IncAxes.p, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> push_cast <;> linarith

/-- **The ordinary test** at a point of an `ord` cone: `V(μ) − J²/Q ≤ 0`. -/
theorem sr2CF_ord_C0 {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}
    (hok : formsOK ax τ0 τ1 τ2 = true) (hwf : groupsWF gs = true)
    (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (ha : a.Valid) (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0)
    (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2) (hord : ordinaryAt gs C = true) :
    srV (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
        (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) -
      sr2GI_J a (sr2GI_s (C.zpt u)) ^ 2 /
        sr2GI_Q a (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) ≤ 0 := by
  have hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k := by
    simp only [formsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, -⟩, -⟩ := hok
    intro k; fin_cases k <;> simp [sr2GI_tau] <;> assumption
  have A := sr2GI_at _ hz0 hz1 hz2
  obtain ⟨d, x, slack, rest, hgsE, hnn⟩ := sr2CF_ord_slack gs C hord
  have hFT : FTok slack d := by
    have hg := groupsWF_ok gs hwf (d, [x, slack]) (by rw [hgsE]; exact List.mem_cons_self ..)
    exact hg slack (by simp)
  have hsl := nonnegAt_sound slack d C hFT hnn u hu
  have hform : slack.1 = sr2GI_fg ax τ0 τ1 τ2 0 1 := by
    have := sr2GI_form hwf hgs 0 1 (by norm_num)
    rw [hgsE] at this; simpa using this
  rw [hform] at hsl
  have hden := sr2CF_den_pos a hax ha hτ (C.zpt u) hz0 hz1 hz2
  have hg0 := sr2GI_g0_C hwf hgs C u hz0 hz1 hz2 a hax hτ (sr2CF_g_pos a ha)
  rw [sr2GI_gRat hwf hgs 0 0 (by norm_num)] at hg0
  have hneg : -((sr2GI_fg ax τ0 τ1 τ2 0 (0 + 1)).eval (C.zpt u) /
      (sr2GI_fg ax τ0 τ1 τ2 0 0).eval (C.zpt u)) ≤ 0 := by
    rw [neg_nonpos]; exact div_nonneg hsl hden.le
  rw [hg0] at hneg
  have hG : 0 < sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
      sr2GI_t (C.zpt u) 2 *
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) 0 ^ 2 := by
    have := A.e_pos; have := A.t_pos 0; have := A.t_pos 1; have := A.t_pos 2
    have := sr2GI_bs_pos (fun k => A.t_pos k) hτ
    positivity
  rcases div_nonpos_iff.mp hneg with h1 | h1
  · exact absurd h1.2 (not_le.mpr hG)
  · exact h1.1

/-- Weighted Cauchy–Schwarz: `Σ gᵢrᵢ ≤ J` from `Q·R ≤ J²`, `R = Σ μᵢrᵢ²`. -/
theorem sr2CF_cs (g r μ : Fin 3 → ℝ) (hμ : ∀ i, 0 < μ i) (hg : ∀ i, 0 < g i)
    (J : ℝ) (hJ : 0 ≤ J)
    (h : (g 0 ^ 2 / μ 0 + g 1 ^ 2 / μ 1 + g 2 ^ 2 / μ 2) *
      (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) ≤ J ^ 2) :
    g 0 * r 0 + g 1 * r 1 + g 2 * r 2 ≤ J := by
  set Q := g 0 ^ 2 / μ 0 + g 1 ^ 2 / μ 1 + g 2 ^ 2 / μ 2 with hQ
  set R := μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2 with hR
  have hQ0 : 0 < Q := by
    have := hμ 0; have := hμ 1; have := hμ 2; have := hg 0; have := hg 1; have := hg 2
    positivity
  rcases eq_or_lt_of_le hJ with hJ0 | hJ0
  · -- `J = 0`: `R ≤ 0`, so every `r_i = 0`
    rw [← hJ0] at h
    have hR0 : R ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_pos hQ0 hc]
    have a0 := mul_nonneg (hμ 0).le (sq_nonneg (r 0))
    have a1 := mul_nonneg (hμ 1).le (sq_nonneg (r 1))
    have a2 := mul_nonneg (hμ 2).le (sq_nonneg (r 2))
    have z0 : μ 0 * r 0 ^ 2 = 0 := by linarith
    have z1 : μ 1 * r 1 ^ 2 = 0 := by linarith
    have z2 : μ 2 * r 2 ^ 2 = 0 := by linarith
    have hr : ∀ i, r i = 0 := fun i => by
      have : μ i * r i ^ 2 = 0 := by fin_cases i <;> assumption
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (hμ i).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
    rw [hr 0, hr 1, hr 2, ← hJ0]; ring_nf; exact le_rfl
  · have key : ∀ i, g i * r i ≤ J / (2 * Q) * (g i ^ 2 / μ i) + Q / (2 * J) * (μ i * r i ^ 2) := by
      intro i
      have hμi := hμ i
      have e : J / (2 * Q) * (g i ^ 2 / μ i) + Q / (2 * J) * (μ i * r i ^ 2) - g i * r i =
          (J * g i - Q * μ i * r i) ^ 2 / (2 * Q * J * μ i) := by
        field_simp; ring
      have : 0 ≤ (J * g i - Q * μ i * r i) ^ 2 / (2 * Q * J * μ i) := by positivity
      linarith
    have hsum : g 0 * r 0 + g 1 * r 1 + g 2 * r 2 ≤ J / (2 * Q) * Q + Q / (2 * J) * R := by
      have := key 0; have := key 1; have := key 2
      have e : J / (2 * Q) * Q + Q / (2 * J) * R =
          (J / (2 * Q) * (g 0 ^ 2 / μ 0) + Q / (2 * J) * (μ 0 * r 0 ^ 2)) +
          (J / (2 * Q) * (g 1 ^ 2 / μ 1) + Q / (2 * J) * (μ 1 * r 1 ^ 2)) +
          (J / (2 * Q) * (g 2 ^ 2 / μ 2) + Q / (2 * J) * (μ 2 * r 2 ^ 2)) := by
        rw [hQ, hR]; ring
      linarith
    have h2 : Q / (2 * J) * R ≤ J / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h3 : J / (2 * Q) * Q = J / 2 := by field_simp
    linarith

/-- **The ordinary test gives no price violation** (cap.md §2): with `J ≥ 0` and
`V(μ) − J²/Q ≤ 0` at positive masses `μ`, every Zhou placement with sides `s(z)` has the
first barycenter as a share placement with price `≤ a.price`. -/
theorem sr2CF_ptOK_of_C0 (a : IncAxes) (ha : a.Valid) (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (μ : Fin 3 → ℝ) (hμ : ∀ i, 0 < μ i)
    (hμ1 : μ 0 + μ 1 + μ 2 = 1) (hJ : 0 ≤ sr2GI_J a (sr2CS2_s z₀ z₁ z₂))
    (hC : srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ -
      sr2GI_J a (sr2CS2_s z₀ z₁ z₂) ^ 2 / sr2GI_Q a μ ≤ 0) : Sr2CFPtOK a z₀ z₁ z₂ := by
  intro Z f₁ f₂ f₀
  have F := zb_axes_facts a ha

  have hsf : 0 < sr2CS2_e z₀ z₁ z₂ ∧ ∀ k, 0 < sr2CS2_s z₀ z₁ z₂ k ∧ sr2CS2_s z₀ z₁ z₂ k < 1 ∧
      0 < sr2CS2_t z₀ z₁ z₂ k := sr_simplex_facts z₀ z₁ z₂ hz₀ hz₁ hz₂
  obtain ⟨O, d, hd₀, hd₁, hd₂, hch⟩ :=
    zbChordExists_of_B1 (zbChordB1_of_sector (zbSectorChord_of_tri zbChordTri_done)) Z
      ![μ 0, μ 1, μ 2]
      (fun i => by fin_cases i <;> simp [hμ 0, hμ 1, hμ 2])
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hμ1)
  have hR := zbVarianceAlg_done ![z₀, z₁, z₂] ![μ 0, μ 1, μ 2]
    ![dist O Z.A, dist O Z.C, dist O Z.B] d
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simp [hμ 0, hμ 1, hμ 2])
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hμ1) hch
    (fun k => by
      fin_cases k
      · simpa using hd₀.trans f₀
      · simpa [f₁] using hd₁
      · simpa [f₂] using hd₂)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hR
  -- `fV = V(μ)`
  have hV : fV z₀ z₁ z₂ (μ 0) (μ 1) (μ 2) =
      srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ := by
    rw [srV_eq_zbVt (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ rfl rfl rfl rfl (hsf.2 0).2.2.ne' (hsf.2 1).2.2.ne'
      (hsf.2 2).2.2.ne' hμ1]
    simp only [fV, zbVt]
    rfl
  rw [hV] at hR
  set J := sr2GI_J a (sr2CS2_s z₀ z₁ z₂)
  set Q := sr2GI_Q a μ
  have hg := sr2CF_g_pos a ha
  have hQ0 : 0 < Q := by
    have := hg 0; have := hg 1; have := hg 2; have := hμ 0; have := hμ 1; have := hμ 2
    simp only [Q, sr2GI_Q]; positivity
  have hQV : Q * srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ ≤ J ^ 2 := by
    have h1 : srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ ≤ J ^ 2 / Q := by
      linarith
    rw [le_div_iff₀ hQ0] at h1; linarith
  have hcs := sr2CF_cs (sr2GI_g a) ![dist O Z.A, dist O Z.C, dist O Z.B] μ hμ hg J hJ (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc _ ≤ Q * srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ :=
          mul_le_mul_of_nonneg_left hR hQ0.le
      _ ≤ J ^ 2 := hQV)
  simp only [sr2GI_g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hcs
  refine ⟨O, ?_⟩
  unfold capPrice
  have hJdef : J = (a.price : ℝ) - (0 * sr2CS2_s z₀ z₁ z₂ 0 +
      ((a.w : ℝ) - a.p) * sr2CS2_s z₀ z₁ z₂ 1 + ((a.l : ℝ) - a.q) * sr2CS2_s z₀ z₁ z₂ 2) := rfl
  have hs0 : sr2CS2_s z₀ z₁ z₂ 0 = fs z₀ z₁ z₂ z₀ := rfl
  have hs1 : sr2CS2_s z₀ z₁ z₂ 1 = fs z₀ z₁ z₂ z₁ := rfl
  have hs2 : sr2CS2_s z₀ z₁ z₂ 2 = fs z₀ z₁ z₂ z₂ := rfl
  rw [hs0, hs1, hs2] at hJdef
  rw [f₁, f₂]
  linarith [hcs, f₀]

/-- **The `ord` half of the leaf facts**: at a positive point of an `ord` cone of a certified
tree, the point certificate holds (so `Sr2CFGood`). -/
theorem sr2CF_ord_good {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel) (a : IncAxes)
    (hax : Sr2GIAxes ax a) (ha : a.Valid) (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁)
    (hz₂ : 0 < z₂) (hord : Sr2CFOrd gs z₀ z₁ z₂) : Sr2CFGood a z₀ z₁ z₂ := by
  obtain ⟨hok, hwf, ⟨bs, hgs⟩, -, -⟩ := hcert
  obtain ⟨C, u, hu, e0, e1, e2, hC⟩ := hord
  have hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k := by
    have hok' := hok
    simp only [formsOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, -⟩, -⟩ := hok'
    intro k; fin_cases k <;> simp [sr2GI_tau] <;> assumption
  have hC0 := sr2CF_ord_C0 hok hwf hgs a hax ha C u hu (e0 ▸ hz₀) (e1 ▸ hz₁) (e2 ▸ hz₂) hC
  have hJ := sr2GI_J_nonneg hok hax (C.zpt u) (e0 ▸ hz₀) (e1 ▸ hz₁) (e2 ▸ hz₂)
  have A := sr2GI_at _ (e0 ▸ hz₀) (e1 ▸ hz₁) (e2 ▸ hz₂)
  have hs : sr2GI_s (C.zpt u) = sr2CS2_s z₀ z₁ z₂ := by
    simp only [sr2GI_s, sr2CS2_s, e0, e1, e2]
  have he : sr2GI_e (C.zpt u) = sr2CS2_e z₀ z₁ z₂ := by
    simp only [sr2GI_e, sr2CS2_e, hs]
  have ht : sr2GI_t (C.zpt u) = sr2CS2_t z₀ z₁ z₂ := by
    funext k; simp only [sr2GI_t, sr2CS2_t, hs, he]
  have hpos : ∀ k, 0 < sr2GI_t (C.zpt u) k := fun k => A.t_pos k
  rw [hs, he, ht] at hC0
  rw [hs] at hJ
  rw [ht] at hpos
  exact @sr2CF_ptOK_of_C0 a ha z₀ z₁ z₂ hz₀ hz₁ hz₂ _
    (sr2GI_mu_pos hpos hτ) (sr2GI_mu_sum hpos hτ) hJ hC0

/-- **The remaining per-leaf fact of one tree** (CapReal + Boost): a full sector cover of the
simplex by certified groups at nodes containing `z` gives a point certificate. -/
def Sr2CFCoverOK (gs : List (ℕ × List FT)) (st : Settings) (a : IncAxes) : Prop :=
  ∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ →
    (∀ ℓ : Fin 3 → ℝ, (∀ i, 0 ≤ ℓ i) → ℓ 0 + ℓ 1 + ℓ 2 = 1 → Sr2CFGroupAt gs st z₀ z₁ z₂ ℓ) →
    Sr2CFPtOK a z₀ z₁ z₂

end Sr2CFOrdSec

end Modular
end APSPResearch
