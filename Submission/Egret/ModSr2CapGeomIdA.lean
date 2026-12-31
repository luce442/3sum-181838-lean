/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapGeomIdA of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapGeomId
set_option maxHeartbeats 1800000

/-!
# the cap checker box ↔ geometry identities, part 2 (ModSr2CapGeomIdA)

Groups 1–4 of `formGroups` (cap.md §§3, 5), actual units, at `z = C.zpt u` with `z_i > 0`,
`s = sr2GI_s z` (`= fs z₀ z₁ z₂ z_i`), `e = Σ s − 2`, `t = 2s − e`, `G = e t₀ t₁ t₂`:

* group 1: `gRat₁ k = τ_k / τ₀`; with `μ_k = t_k(τ_i+τ_j)/Σ_l t_l(τ_m+τ_n)`:
  `μ > 0`, `Σ μ = 1`, `srBeta t μ i / srBeta t μ 0 = τ_i / τ₀`, `srBeta t μ 0 > 0`;
* group 2: `s_k/s₁`, `e/s₁`, `t_k/s₁`, `X = (s₀ − s₂)/s₁`;
* group 3: `hd_i = srBeta t Hst i` (`Hst = t₁ · srHvec`), `gRat₃ 3, 4 = srBeta t srZ 0, 1`;
* group 4: `L = G / s₁²`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIA

/-! ## Evaluation of the atoms -/

theorem sr2GI_evS0 (z : ℕ → ℝ) : (Sr2Cap.fS 0).eval z = sr2GI_S z 0 := rfl
theorem sr2GI_evS1 (z : ℕ → ℝ) : (Sr2Cap.fS 1).eval z = sr2GI_S z 1 := rfl
theorem sr2GI_evS2 (z : ℕ → ℝ) : (Sr2Cap.fS 2).eval z = sr2GI_S z 2 := rfl
theorem sr2GI_evT0 (z : ℕ → ℝ) : (Sr2Cap.fT 0).eval z = sr2GI_T z 0 := rfl
theorem sr2GI_evT1 (z : ℕ → ℝ) : (Sr2Cap.fT 1).eval z = sr2GI_T z 1 := rfl
theorem sr2GI_evT2 (z : ℕ → ℝ) : (Sr2Cap.fT 2).eval z = sr2GI_T z 2 := rfl
theorem sr2GI_evE (z : ℕ → ℝ) : Sr2Cap.fE.eval z = sr2GI_E z := rfl
theorem sr2GI_evD (z : ℕ → ℝ) : Sr2Cap.fDelta.eval z = sr2GI_D z := rfl

/-- The simp set turning a form into an expression in the atoms. -/
macro "sr2GI_ev" : tactic => `(tactic| simp only [Sr2Cap.eK, Sr2Cap.eAdd, Sr2Cap.eSub,
  Sr2Cap.eMul, Sr2Cap.eSq, Sr2Cap.eSc, Sr2Cap.eSum3, Sr2Cap.fa0, Sr2Cap.fa1, Sr2Cap.fa2,
  Sr2Cap.fTriples, Sr2Cap.fA0, Sr2Cap.fA1, Sr2Cap.fA2, Sr2Cap.fA, Sr2Cap.fH, Sr2Cap.fG2,
  Ck.E.eval, sr2GI_evS0, sr2GI_evS1, sr2GI_evS2, sr2GI_evT0, sr2GI_evT1, sr2GI_evT2, sr2GI_evE,
  sr2GI_evD, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_add,
  Int.cast_sub, Int.cast_pow])

/-! ## Abstract identities -/

variable {s t : Fin 3 → ℝ} {e : ℝ} {S T : Fin 3 → ℝ} {E δ : ℝ}

theorem Sr2GIAt.s_ratio (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : s k / s 1 = S k / S 1 := by
  rw [A.hs, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.e_ratio (A : Sr2GIAt s t e S T E δ) : e / s 1 = E / S 1 := by
  rw [A.he, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.t_ratio (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : t k / s 1 = T k / S 1 := by
  rw [A.ht, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.X_ratio (A : Sr2GIAt s t e S T E δ) :
    (s 0 - s 2) / s 1 = (S 0 - S 2) / S 1 := by
  rw [A.hs, A.hs, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.L_ratio (A : Sr2GIAt s t e S T E δ) :
    E * (T 0 * T 1 * T 2) / (δ ^ 2 * S 1 ^ 2) = e * t 0 * t 1 * t 2 / s 1 ^ 2 := by
  rw [A.he, A.ht, A.ht, A.ht, A.hs]; have := A.δpos; have := A.Spos 1; field_simp

theorem Sr2GIAt.e_pos (A : Sr2GIAt s t e S T E δ) : 0 < e := by
  rw [A.he]; exact div_pos A.Epos A.δpos

theorem Sr2GIAt.t_pos (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : 0 < t k := by
  rw [A.ht]; exact div_pos (A.Tpos k) A.δpos

theorem Sr2GIAt.s_pos (A : Sr2GIAt s t e S T E δ) (k : Fin 3) : 0 < s k := by
  rw [A.hs]; exact div_pos (A.Spos k) A.δpos

/-- `Hst = t₁ · H`. -/
noncomputable def sr2GI_Hst (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => t 1 * srHvec i

theorem Sr2GIAt.hd0 (A : Sr2GIAt s t e S T E δ) :
    srBeta t (sr2GI_Hst t) 0 = (T 1 * T 2 + 2 * (T 0 * T 2) - T 0 * T 1) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.hd1 (A : Sr2GIAt s t e S T E δ) :
    srBeta t (sr2GI_Hst t) 1 =
      (-1 : ℝ) * (T 1 * T 2 + 2 * (T 0 * T 2) + T 0 * T 1) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.hd2 (A : Sr2GIAt s t e S T E δ) :
    srBeta t (sr2GI_Hst t) 2 = (T 0 * T 1 + 2 * (T 0 * T 2) - T 1 * T 2) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.pZ0 (A : Sr2GIAt s t e S T E δ) :
    srBeta t srZ 0 = 2 * δ * (T 2 + T 0) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, srZ, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.pZ1 (A : Sr2GIAt s t e S T E δ) :
    srBeta t srZ 1 = 2 * δ * (T 0 - T 2) / (4 * (T 0 * T 2)) := by
  have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.δpos
  simp only [srBeta, srZ, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp; ring

theorem Sr2GIAt.pZ2 (_A : Sr2GIAt s t e S T E δ) : srBeta t srZ 2 = -srBeta t srZ 0 := by
  simp only [srBeta, srZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ## The masses of the stronger test -/

/-- `mass_k = τ_i + τ_j` for cyclic `(k, i, j)`. -/
def sr2GI_mass (τ : Fin 3 → ℝ) (k : Fin 3) : ℝ := τ (k + 1) + τ (k + 2)

/-- `Σ_l t_l mass_l`. -/
noncomputable def sr2GI_msum (t τ : Fin 3 → ℝ) : ℝ :=
  t 0 * sr2GI_mass τ 0 + t 1 * sr2GI_mass τ 1 + t 2 * sr2GI_mass τ 2

/-- `μ_k = t_k mass_k / Σ_l t_l mass_l`. -/
noncomputable def sr2GI_mu (t τ : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  t k * sr2GI_mass τ k / sr2GI_msum t τ

theorem sr2GI_msum_pos {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) :
    0 < sr2GI_msum t τ := by
  have := ht 0; have := ht 1; have := ht 2; have := hτ 0; have := hτ 1; have := hτ 2
  unfold sr2GI_msum sr2GI_mass
  simp only [Fin.isValue, Fin.reduceAdd]
  positivity

theorem sr2GI_mu_pos {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) (k : Fin 3) :
    0 < sr2GI_mu t τ k := by
  unfold sr2GI_mu
  have := sr2GI_msum_pos ht hτ
  have : 0 < sr2GI_mass τ k := by unfold sr2GI_mass; linarith [hτ (k + 1), hτ (k + 2)]
  have := ht k
  positivity

theorem sr2GI_mu_sum {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) :
    sr2GI_mu t τ 0 + sr2GI_mu t τ 1 + sr2GI_mu t τ 2 = 1 := by
  have := sr2GI_msum_pos ht hτ
  unfold sr2GI_mu
  rw [← add_div, ← add_div, div_eq_one_iff_eq this.ne']
  rfl

/-- `β_i(μ) = τ_i / Σ_l t_l mass_l`. -/
theorem sr2GI_beta_mu {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) (i : Fin 3) :
    srBeta t (sr2GI_mu t τ) i = τ i / sr2GI_msum t τ := by
  have := sr2GI_msum_pos ht hτ
  have := ht 0; have := ht 1; have := ht 2
  fin_cases i <;>
  · simp only [srBeta, sr2GI_mu, sr2GI_mass, Fin.isValue, Fin.reduceAdd, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
    field_simp; ring

theorem sr2GI_bs_pos {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) :
    0 < srBeta t (sr2GI_mu t τ) 0 := by
  rw [sr2GI_beta_mu ht hτ]; exact div_pos (hτ 0) (sr2GI_msum_pos ht hτ)

theorem sr2GI_beta_ratio {t τ : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) (hτ : ∀ k, 0 < τ k) (i : Fin 3) :
    srBeta t (sr2GI_mu t τ) i / srBeta t (sr2GI_mu t τ) 0 = τ i / τ 0 := by
  rw [sr2GI_beta_mu ht hτ, sr2GI_beta_mu ht hτ]
  have := sr2GI_msum_pos ht hτ; have := hτ 0
  field_simp

/-! ## The ratios of `gs` at `z = C.zpt u` -/

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

/-- The integer scales as a real triple. -/
noncomputable def sr2GI_tau (τ0 τ1 τ2 : ℤ) : Fin 3 → ℝ := ![(τ0 : ℝ), (τ1 : ℝ), (τ2 : ℝ)]

theorem sr2GI_g1 (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 1 (0, [])) C u k = sr2GI_tau τ0 τ1 τ2 k / sr2GI_tau τ0 τ1 τ2 0 := by
  rw [sr2GI_gRat hwf hgs 1 k (by norm_num)]
  fin_cases k <;> rfl

/-- Group 1 at a positive point: the box `B_i` encloses `β_i(μ)/β_0(μ)`. -/
theorem sr2GI_g1_beta (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) {t : Fin 3 → ℝ} (ht : ∀ k, 0 < t k)
    (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 1 (0, [])) C u k =
      srBeta t (sr2GI_mu t (sr2GI_tau τ0 τ1 τ2)) k /
        srBeta t (sr2GI_mu t (sr2GI_tau τ0 τ1 τ2)) 0 := by
  rw [sr2GI_g1 hwf hgs, sr2GI_beta_ratio ht hτ]

section AtZ

variable (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
include hwf hgs hz0 hz1 hz2

theorem sr2GI_g2_s (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u k = sr2GI_s (C.zpt u) k / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 k (by norm_num), (sr2GI_at _ hz0 hz1 hz2).s_ratio]
  fin_cases k <;> rfl

theorem sr2GI_g2_e :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u 3 = sr2GI_e (C.zpt u) / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 3 (by norm_num), (sr2GI_at _ hz0 hz1 hz2).e_ratio]; rfl

theorem sr2GI_g2_t (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u (k + 4) =
      sr2GI_t (C.zpt u) k / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 (k + 4) (by omega), (sr2GI_at _ hz0 hz1 hz2).t_ratio]
  fin_cases k <;> rfl

theorem sr2GI_g2_X :
    Sr2Cap.gRat (gs.getD 2 (0, [])) C u 7 =
      (sr2GI_s (C.zpt u) 0 - sr2GI_s (C.zpt u) 2) / sr2GI_s (C.zpt u) 1 := by
  rw [sr2GI_gRat hwf hgs 2 7 (by norm_num), (sr2GI_at _ hz0 hz1 hz2).X_ratio]
  rfl

theorem sr2GI_g4_L :
    Sr2Cap.gRat (gs.getD 4 (0, [])) C u 0 =
      sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 * sr2GI_t (C.zpt u) 2 /
        sr2GI_s (C.zpt u) 1 ^ 2 := by
  rw [sr2GI_gRat hwf hgs 4 0 (by norm_num), ← (sr2GI_at _ hz0 hz1 hz2).L_ratio]
  show Ck.E.eval _ (Sr2Cap.eMul Sr2Cap.fE Sr2Cap.fTriples) /
    Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSq Sr2Cap.fDelta) (Sr2Cap.eSq (Sr2Cap.fS 1))) = _
  sr2GI_ev
  ring

theorem sr2GI_g3_hd (k : Fin 3) :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u k = srBeta (sr2GI_t (C.zpt u))
      (sr2GI_Hst (sr2GI_t (C.zpt u))) k := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 3 k (by omega)]
  fin_cases k
  · show Ck.E.eval _ (Sr2Cap.eSub (Sr2Cap.eAdd Sr2Cap.fa0 (Sr2Cap.eSc 2 Sr2Cap.fa1))
      Sr2Cap.fa2) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ _ 0
    rw [A.hd0]; sr2GI_ev
  · show Ck.E.eval _ (Sr2Cap.eSc (-1) (Sr2Cap.eAdd (Sr2Cap.eAdd Sr2Cap.fa0
      (Sr2Cap.eSc 2 Sr2Cap.fa1)) Sr2Cap.fa2)) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) =
      srBeta _ _ 1
    rw [A.hd1]; sr2GI_ev
  · show Ck.E.eval _ (Sr2Cap.eSub (Sr2Cap.eAdd Sr2Cap.fa2 (Sr2Cap.eSc 2 Sr2Cap.fa1))
      Sr2Cap.fa0) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ _ 2
    rw [A.hd2]; sr2GI_ev

theorem sr2GI_g3_pZ0 :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 3 = srBeta (sr2GI_t (C.zpt u)) srZ 0 := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 3 3 (by omega)]
  show Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 2 Sr2Cap.fDelta) (Sr2Cap.eAdd (Sr2Cap.fT 2)
      (Sr2Cap.fT 0))) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ srZ 0
  rw [A.pZ0]; sr2GI_ev

theorem sr2GI_g3_pZ1 :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 4 = srBeta (sr2GI_t (C.zpt u)) srZ 1 := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 3 4 (by omega)]
  show Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 2 Sr2Cap.fDelta) (Sr2Cap.eSub (Sr2Cap.fT 0)
      (Sr2Cap.fT 2))) / Ck.E.eval _ (Sr2Cap.eSc 4 Sr2Cap.fa1) = srBeta _ srZ 1
  rw [A.pZ1]; sr2GI_ev

end AtZ

end Sr2GIA

end Modular
end APSPResearch
