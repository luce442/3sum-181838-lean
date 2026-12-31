/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapGeomIdC of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapGeomIdU
set_option maxHeartbeats 1800000

/-!
# the cap checker box ↔ geometry identities, part 4: the ordinary slack `C` (ModSr2CapGeomIdC)

Reference: cap.md §2 (`C₀ = V(μ) − (π − b·s)²/Σ g_i²/μ_i`), §3 (`C = C₀/(G b_*²) + …`), §7, and
group 0 of `formGroups` (`fSlackDen`). Actual units at `z = C.zpt u` (`z_i > 0`).

Pairing (contact era, `zb_share_at_O`; sites `A, C, B` = `0, 1, 2`): `s₀ = d(B,C)`, `s₁ = d(A,B)`,
`s₂ = d(A,C)`, `b = (1, w − p, l − q)`, `g = (a.t, a.q, a.p) = ((r+m−d)/2, (r+d)/2, m/2)`
paired with `r₀ = d(O,A)`, `r₁ = d(O,C)`, `r₂ = d(O,B)`. The checker's primitive integer axes
are these times `c` (`Sr2GIAxes`): `fJ ax = 2c·δ·J`, `g_int = 2c·g`.

* `sr2GI_g0_C`: `−gRat₀ 0 = (srV s t e μ − J²/Q)/(G b_*²)` with
  `J = price − (0 s₀ + (w−p)s₁ + (l−q)s₂)`, `Q = Σ g_i²/μ_i`, `μ = sr2GI_mu t τ`,
  `b_* = srBeta t μ 0`; hence `BoxSem.C_ge` gives `(V(μ) − J²/Q)/(G b_*²) ≤ C.lo / 10¹⁴`.
* `sr2GI_J_nonneg`: `formsOK ⇒ J ≥ 0` at every positive point.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIC

/-- `H_f = Σ mass_k T_k`. -/
def sr2GI_Hf (T τ : Fin 3 → ℝ) : ℝ :=
  sr2GI_mass τ 0 * T 0 + sr2GI_mass τ 1 * T 1 + sr2GI_mass τ 2 * T 2

/-- `V_f = Σ_cyc mass_i mass_j T_i T_j S_k² − q E T₀T₁T₂`, `q = Σ_cyc τ_i τ_j`. -/
def sr2GI_Vf (S T : Fin 3 → ℝ) (E : ℝ) (τ : Fin 3 → ℝ) : ℝ :=
  sr2GI_mass τ 1 * sr2GI_mass τ 2 * (T 1 * T 2) * S 0 ^ 2 +
    sr2GI_mass τ 2 * sr2GI_mass τ 0 * (T 2 * T 0) * S 1 ^ 2 +
    sr2GI_mass τ 0 * sr2GI_mass τ 1 * (T 0 * T 1) * S 2 ^ 2 -
    (τ 0 * τ 1 + τ 1 * τ 2 + τ 2 * τ 0) * E * (T 0 * T 1 * T 2)

/-- `G_f = Σ_cyc g_k² mass_i mass_j T_i T_j`. -/
def sr2GI_Gf (T τ g : Fin 3 → ℝ) : ℝ :=
  g 0 ^ 2 * sr2GI_mass τ 1 * sr2GI_mass τ 2 * (T 1 * T 2) +
    g 1 ^ 2 * sr2GI_mass τ 2 * sr2GI_mass τ 0 * (T 2 * T 0) +
    g 2 ^ 2 * sr2GI_mass τ 0 * sr2GI_mass τ 1 * (T 0 * T 1)

variable {s t : Fin 3 → ℝ} {e : ℝ} {S T : Fin 3 → ℝ} {E δ : ℝ}

theorem sr2GI_mass_pos {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k) (k : Fin 3) : 0 < sr2GI_mass τ k := by
  unfold sr2GI_mass; linarith [hτ (k + 1), hτ (k + 2)]

theorem Sr2GIAt.msum_eq (A : Sr2GIAt s t e S T E δ) (τ : Fin 3 → ℝ) :
    sr2GI_msum t τ = sr2GI_Hf T τ / δ := by
  have := A.δpos
  unfold sr2GI_msum sr2GI_Hf; rw [A.ht, A.ht, A.ht]; field_simp

theorem Sr2GIAt.Hf_pos (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k) :
    0 < sr2GI_Hf T τ := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  have := sr2GI_mass_pos hτ 0; have := sr2GI_mass_pos hτ 1; have := sr2GI_mass_pos hτ 2
  unfold sr2GI_Hf; positivity

theorem Sr2GIAt.mu_eq (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k)
    (k : Fin 3) : sr2GI_mu t τ k = T k * sr2GI_mass τ k / sr2GI_Hf T τ := by
  have := A.δpos; have := A.Hf_pos hτ
  unfold sr2GI_mu; rw [A.msum_eq, A.ht]; field_simp

/-- `V(μ) = V_f / (δ² H_f²)`. -/
theorem Sr2GIAt.V_mu (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k) :
    srV s t e (sr2GI_mu t τ) = sr2GI_Vf S T E τ / (δ ^ 2 * sr2GI_Hf T τ ^ 2) := by
  have hV : srV s t e (sr2GI_mu t τ) = -srUForm s t e (sr2GI_mu t τ) (sr2GI_mu t τ) +
      ∑ i : Fin 3, sr2GI_mu t τ i * srYSq t e i := by
    unfold srV srUForm; ring
  rw [hV, A.uform]
  have := A.δpos; have := A.Hf_pos hτ; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  have := A.Epos
  simp only [Fin.sum_univ_three, srYSq, A.mu_eq hτ, A.he, A.ht, sr2GI_Vf, sr2GI_A, sr2GI_Hf]
  unfold sr2GI_mass at *
  simp only [Fin.isValue, Fin.reduceAdd] at *
  field_simp
  ring

/-- **The ordinary slack identity** (abstract form). `Jz = κ δ J`, `gz = κ g`. -/
theorem Sr2GIAt.C_eq (A : Sr2GIAt s t e S T E δ) {τ : Fin 3 → ℝ} (hτ : ∀ k, 0 < τ k)
    (J Jz κ : ℝ) (g gz : Fin 3 → ℝ) (hκ : 0 < κ) (hg : ∀ k, 0 < g k)
    (hJz : Jz = κ * δ * J) (hgz : ∀ k, gz k = κ * g k) :
    (srV s t e (sr2GI_mu t τ) -
        J ^ 2 / (g 0 ^ 2 / sr2GI_mu t τ 0 + g 1 ^ 2 / sr2GI_mu t τ 1 + g 2 ^ 2 / sr2GI_mu t τ 2)) /
      (e * t 0 * t 1 * t 2 * srBeta t (sr2GI_mu t τ) 0 ^ 2) =
    -((Jz ^ 2 * sr2GI_Hf T τ *
          (sr2GI_mass τ 0 * sr2GI_mass τ 1 * sr2GI_mass τ 2 * (T 0 * T 1 * T 2)) -
        sr2GI_Vf S T E τ * sr2GI_Gf T τ gz) /
      (sr2GI_Gf T τ gz * (τ 0 ^ 2 * (E * (T 0 * T 1 * T 2))))) := by
  have := A.δpos; have hH := A.Hf_pos hτ; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  have := A.Epos; have := hτ 0; have := hg 0; have := hg 1; have := hg 2
  have hm0 := sr2GI_mass_pos hτ 0; have hm1 := sr2GI_mass_pos hτ 1
  have hm2 := sr2GI_mass_pos hτ 2
  have hGf : 0 < sr2GI_Gf T τ g := by unfold sr2GI_Gf; positivity
  have hGz : sr2GI_Gf T τ gz = κ ^ 2 * sr2GI_Gf T τ g := by
    unfold sr2GI_Gf; rw [hgz, hgz, hgz]; ring
  have hQ : g 0 ^ 2 / sr2GI_mu t τ 0 + g 1 ^ 2 / sr2GI_mu t τ 1 + g 2 ^ 2 / sr2GI_mu t τ 2 =
      sr2GI_Gf T τ g * sr2GI_Hf T τ /
        (T 0 * T 1 * T 2 * (sr2GI_mass τ 0 * sr2GI_mass τ 1 * sr2GI_mass τ 2)) := by
    rw [A.mu_eq hτ, A.mu_eq hτ, A.mu_eq hτ]; unfold sr2GI_Gf; field_simp
  have hb : srBeta t (sr2GI_mu t τ) 0 = τ 0 * δ / sr2GI_Hf T τ := by
    rw [sr2GI_beta_mu (fun k => A.t_pos k) hτ, A.msum_eq]; field_simp
  rw [A.V_mu hτ, hQ, hb, hGz, hJz, A.he, A.ht, A.ht, A.ht]
  field_simp
  ring

/-! ## The checker's axes and the contact-era `IncAxes` -/

/-- The primitive integer axes `ax` are `c` times the rational axes `a`. -/
def Sr2GIAxes (ax : Sr2Cap.Axes) (a : IncAxes) : Prop :=
  (0 : ℝ) < ax.c ∧ (a.l : ℝ) = ax.l / ax.c ∧ (a.w : ℝ) = ax.w / ax.c ∧ (a.r : ℝ) = ax.r / ax.c ∧
    (a.m : ℝ) = ax.m / ax.c ∧ (a.d : ℝ) = ax.d / ax.c ∧ (a.price : ℝ) = ax.p / ax.c

/-- `J = price − (0 s₀ + (w − p) s₁ + (l − q) s₂)` (the dense-pair cost gap at upper sides `s`). -/
noncomputable def sr2GI_J (a : IncAxes) (s : Fin 3 → ℝ) : ℝ :=
  (a.price : ℝ) - (0 * s 0 + ((a.w : ℝ) - a.p) * s 1 + ((a.l : ℝ) - a.q) * s 2)

/-- The auxiliary weights `g = (a.t, a.q, a.p)` (paired with `d(O,A), d(O,C), d(O,B)`). -/
noncomputable def sr2GI_g (a : IncAxes) : Fin 3 → ℝ := ![(a.t : ℝ), (a.q : ℝ), (a.p : ℝ)]

/-- `Q = Σ g_i²/μ_i`. -/
noncomputable def sr2GI_Q (a : IncAxes) (μ : Fin 3 → ℝ) : ℝ :=
  sr2GI_g a 0 ^ 2 / μ 0 + sr2GI_g a 1 ^ 2 / μ 1 + sr2GI_g a 2 ^ 2 / μ 2

theorem sr2GI_fJ_eval (ax : Sr2Cap.Axes) (z : ℕ → ℝ) :
    (Sr2Cap.fJ ax).eval z = 2 * (ax.p : ℝ) * sr2GI_D z -
      (0 * sr2GI_S z 0 + (2 * (ax.w : ℝ) - ax.m) * sr2GI_S z 1 +
        (2 * (ax.l : ℝ) - ax.r - ax.d) * sr2GI_S z 2) := by
  simp only [Sr2Cap.fJ]; sr2GI_ev; simp only [Int.cast_zero]

/-- `fJ ax = 2c·δ·J`. -/
theorem Sr2GIAt.J_eq {a : IncAxes} {ax : Sr2Cap.Axes} (hax : Sr2GIAxes ax a) (z : ℕ → ℝ)
    (A : Sr2GIAt (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_S z) (sr2GI_T z) (sr2GI_E z)
      (sr2GI_D z)) :
    (Sr2Cap.fJ ax).eval z = 2 * ax.c * sr2GI_D z * sr2GI_J a (sr2GI_s z) := by
  obtain ⟨hc, hl, hw, hr, hm, hd, hp⟩ := hax
  have := A.δpos
  rw [sr2GI_fJ_eval]
  simp only [sr2GI_J, IncAxes.p, IncAxes.q, A.hs]
  push_cast
  rw [hl, hw, hr, hm, hd, hp]
  field_simp
  ring

/-- `J ≥ 0` at every positive point (from `formsOK`). -/
theorem sr2GI_J_nonneg {a : IncAxes} {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ}
    (hok : Sr2Cap.formsOK ax τ0 τ1 τ2 = true) (hax : Sr2GIAxes ax a) (z : ℕ → ℝ)
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) : 0 ≤ sr2GI_J a (sr2GI_s z) := by
  have A := sr2GI_at z hz0 hz1 hz2
  simp only [Sr2Cap.formsOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hdeg⟩, hnn⟩ := hok
  have key := Sr2Cap.nonnegAt_sound (Sr2Cap.fJ ax, (Sr2Cap.fJ ax).bnd (fun _ => 1)) 3
    Sr2Cap.Cone3.root ⟨hdeg, rfl⟩ hnn (fun i => |z i|) (fun i => abs_nonneg _)
  have hpt : ∀ w : ℕ → ℝ, w 0 = z 0 → w 1 = z 1 → w 2 = z 2 →
      (Sr2Cap.fJ ax).eval w = (Sr2Cap.fJ ax).eval z := by
    intro w h0 h1 h2
    rw [sr2GI_fJ_eval, sr2GI_fJ_eval, sr2GI_D_eq, sr2GI_D_eq, sr2GI_S_eq, sr2GI_S_eq,
      sr2GI_S_eq, sr2GI_S_eq, sr2GI_S_eq, sr2GI_S_eq]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, h0, h1, h2]
  rw [hpt _ (by simp [Sr2Cap.Cone3.zpt, Ck.zr, Sr2Cap.Cone3.toCk, Sr2Cap.Cone3.root,
      Sr2Cap.Cone3.vert, Sr2Cap.Vx.get, abs_of_pos hz0])
    (by simp [Sr2Cap.Cone3.zpt, Ck.zr, Sr2Cap.Cone3.toCk, Sr2Cap.Cone3.root,
      Sr2Cap.Cone3.vert, Sr2Cap.Vx.get, abs_of_pos hz1])
    (by simp [Sr2Cap.Cone3.zpt, Ck.zr, Sr2Cap.Cone3.toCk, Sr2Cap.Cone3.root,
      Sr2Cap.Cone3.vert, Sr2Cap.Vx.get, abs_of_pos hz2]),
    A.J_eq hax] at key
  have := A.δpos
  have hc : (0 : ℝ) < 2 * ax.c * sr2GI_D z := by have := hax.1; positivity
  exact (mul_nonneg_iff_of_pos_left hc).mp key

/-! ## Group 0 at `z = C.zpt u` -/

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

section AtZ

variable (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
include hwf hgs hz0 hz1 hz2

/-- **Group 0**: `−gRat₀ 0 = (V(μ) − J²/Q)/(G b_*²)`. -/
theorem sr2GI_g0_C (a : IncAxes) (hax : Sr2GIAxes ax a)
    (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) (hg : ∀ k, 0 < sr2GI_g a k) :
    -Sr2Cap.gRat (gs.getD 0 (0, [])) C u 0 =
      (srV (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) -
        sr2GI_J a (sr2GI_s (C.zpt u)) ^ 2 /
          sr2GI_Q a (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2))) /
      (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 * sr2GI_t (C.zpt u) 2 *
        srBeta (sr2GI_t (C.zpt u)) (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) 0 ^ 2) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  set z := C.zpt u
  set gz : Fin 3 → ℝ := ![((ax.r + ax.m - ax.d : ℤ) : ℝ), ((ax.r + ax.d : ℤ) : ℝ), ((ax.m : ℤ) : ℝ)]
  have hc := hax.1
  have hgz : ∀ k, gz k = 2 * ax.c * sr2GI_g a k := by
    obtain ⟨hc, hl, hw, hr, hm, hd, hp⟩ := hax
    intro k; fin_cases k <;>
    · simp only [gz, sr2GI_g, IncAxes.t, IncAxes.q, IncAxes.p, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      simp only [hr, hm, hd]
      field_simp
  unfold sr2GI_Q
  rw [A.C_eq hτ (sr2GI_J a (sr2GI_s z)) ((Sr2Cap.fJ ax).eval z) (2 * ax.c) (sr2GI_g a) gz
    (by positivity) hg (by rw [A.J_eq hax]) hgz]
  rw [sr2GI_gRat hwf hgs 0 0 (by norm_num)]
  have hsl : (sr2GI_fg ax τ0 τ1 τ2 0 1).eval z =
      (Sr2Cap.fJ ax).eval z ^ 2 * sr2GI_Hf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) *
          (sr2GI_mass (sr2GI_tau τ0 τ1 τ2) 0 * sr2GI_mass (sr2GI_tau τ0 τ1 τ2) 1 *
            sr2GI_mass (sr2GI_tau τ0 τ1 τ2) 2 * (sr2GI_T z 0 * sr2GI_T z 1 * sr2GI_T z 2)) -
        sr2GI_Vf (sr2GI_S z) (sr2GI_T z) (sr2GI_E z) (sr2GI_tau τ0 τ1 τ2) *
          sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz := by
    show (Sr2Cap.fSlackDen ax τ0 τ1 τ2).2.eval z = _
    simp only [Sr2Cap.fSlackDen]
    sr2GI_ev
    simp only [sr2GI_Hf, sr2GI_Vf, sr2GI_Gf, sr2GI_mass, sr2GI_tau, gz, Fin.isValue,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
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
  rw [hsl, hden]

end AtZ

end Sr2GIC

end Modular
end APSPResearch
