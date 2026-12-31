/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapGeomIdU of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapGeomIdA
set_option maxHeartbeats 1800000

/-!
# the cap checker box ↔ geometry identities, part 3: the `U` forms (ModSr2CapGeomIdU)

Reference: cap.md §§1, 3 (`U`, `H_* = t₁H`, `P_* = Z − a H_*`, `h`, `R`), groups 3, 5, 6, 7 of
`formGroups`. Actual units at `z = C.zpt u` (`z_i > 0`), `s, e, t` as in ModSr2CapGeomId,
`G = e t₀ t₁ t₂`, `Hst = t₁ · srHvec`, `a = U(Hst, Z)/U(Hst, Hst)`, `Pst = Z − a·Hst`:

* `Sr2GIAt.uform`: `U(a, b)` in the atoms, with `U_ij = A_k / (4 T_i T_j δ²)`;
* `sr2GI_g7_a`: `gRat₇ 0 = a`; `sr2GI_g5_h`: `gRat₅ 0 = U(Hst, Hst)/G`;
  `sr2GI_g6_ZZ`: `gRat₆ 0 = U(Z, Z)/G`;
* `sr2GI_R`: `gRat₆ 0 − gRat₇ 0² · gRat₅ 0 = U(Pst, Pst)/G` (when `U(Hst, Hst) ≠ 0`, e.g. from the
  box: `sr2GI_h_ne`); `sr2GI_perp`: `U(Hst, Pst) = 0`;
* `sr2GI_pd`: `gRat₃ 3 − gRat₇ 0 · gRat₃ 0 = β₀(Pst)` etc. (the three `BoxSem.pd` values).
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIU

/-- `A_k = 4 S_k² T_i T_j − E T_k (T_i + T_j)²`. -/
def sr2GI_A (S T : Fin 3 → ℝ) (E : ℝ) (k i j : Fin 3) : ℝ :=
  4 * S k ^ 2 * T i * T j - E * T k * (T i + T j) ^ 2

variable {s t : Fin 3 → ℝ} {e : ℝ} {S T : Fin 3 → ℝ} {E δ : ℝ}

theorem Sr2GIAt.two_sub (A : Sr2GIAt s t e S T E δ) (k i j : Fin 3)
    (hk : S i + S j + S k = S 0 + S 1 + S 2) :
    2 - s k = (T i + T j) / (2 * δ) := by
  have := A.δpos
  rw [A.hs, A.hT, A.hT]
  field_simp
  linarith [A.hsum]

theorem Sr2GIAt.entry (A : Sr2GIAt s t e S T E δ) (k i j : Fin 3)
    (hk : S i + S j + S k = S 0 + S 1 + S 2) :
    s k ^ 2 - e * t k * (2 - s k) ^ 2 / (t i * t j) =
      sr2GI_A S T E k i j / (4 * T i * T j * δ ^ 2) := by
  have := A.δpos; have := A.Tpos i; have := A.Tpos j
  rw [A.two_sub k i j hk, A.hs, A.he, A.ht, A.ht, A.ht]
  unfold sr2GI_A
  field_simp
  ring

/-- `U(a, b)` in the atoms. -/
theorem Sr2GIAt.uform (A : Sr2GIAt s t e S T E δ) (a b : Fin 3 → ℝ) :
    srUForm s t e a b =
      -((a 0 * b 1 + a 1 * b 0) * (sr2GI_A S T E 2 0 1 / (4 * T 0 * T 1 * δ ^ 2)) +
        (a 0 * b 2 + a 2 * b 0) * (sr2GI_A S T E 1 0 2 / (4 * T 0 * T 2 * δ ^ 2)) +
        (a 1 * b 2 + a 2 * b 1) * (sr2GI_A S T E 0 1 2 / (4 * T 1 * T 2 * δ ^ 2))) / 2 := by
  have e01 := A.entry 2 0 1 (by ring)
  have e02 := A.entry 1 0 2 (by ring)
  have e12 := A.entry 0 1 2 (by ring)
  have e10 := A.entry 2 1 0 (by ring)
  have e20 := A.entry 1 2 0 (by ring)
  have e21 := A.entry 0 2 1 (by ring)
  have s10 : sr2GI_A S T E 2 1 0 / (4 * T 1 * T 0 * δ ^ 2) =
      sr2GI_A S T E 2 0 1 / (4 * T 0 * T 1 * δ ^ 2) := by unfold sr2GI_A; ring
  have s20 : sr2GI_A S T E 1 2 0 / (4 * T 2 * T 0 * δ ^ 2) =
      sr2GI_A S T E 1 0 2 / (4 * T 0 * T 2 * δ ^ 2) := by unfold sr2GI_A; ring
  have s21 : sr2GI_A S T E 0 2 1 / (4 * T 2 * T 1 * δ ^ 2) =
      sr2GI_A S T E 0 1 2 / (4 * T 1 * T 2 * δ ^ 2) := by unfold sr2GI_A; ring
  unfold srUForm srUEntry
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_false,
    show zbThird 0 1 = 2 from rfl, show zbThird 0 2 = 1 from rfl,
    show zbThird 1 0 = 2 from rfl, show zbThird 1 2 = 0 from rfl,
    show zbThird 2 0 = 1 from rfl, show zbThird 2 1 = 0 from rfl]
  rw [e01, e02, e12, e10, e20, e21, s10, s20, s21]
  ring

/-- `hform = 2T₀A₀ + 2T₂A₂ − T₁A₁`. -/
def sr2GI_hf (S T : Fin 3 → ℝ) (E : ℝ) : ℝ :=
  2 * T 0 * sr2GI_A S T E 0 1 2 + 2 * T 2 * sr2GI_A S T E 2 0 1 - T 1 * sr2GI_A S T E 1 2 0

/-- `g₂ = 2(T₂A₂ − T₀A₀)`. -/
def sr2GI_g2f (S T : Fin 3 → ℝ) (E : ℝ) : ℝ :=
  2 * (T 2 * sr2GI_A S T E 2 0 1 - T 0 * sr2GI_A S T E 0 1 2)

theorem Sr2GIAt.uHH (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) =
      sr2GI_hf S T E * T 1 / (16 * T 0 * T 2 * δ ^ 4) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  rw [A.uform]
  simp only [sr2GI_Hst, srHvec, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sr2GI_hf, sr2GI_A]
  field_simp
  ring

theorem Sr2GIAt.uHZ (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e (sr2GI_Hst t) srZ = sr2GI_g2f S T E * δ / (16 * T 0 * T 2 * δ ^ 4) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  rw [A.uform]
  simp only [sr2GI_Hst, srHvec, srZ, A.ht, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sr2GI_g2f, sr2GI_A]
  field_simp
  ring

theorem Sr2GIAt.uZZ (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e srZ srZ = sr2GI_A S T E 1 2 0 / (4 * T 0 * T 2 * δ ^ 2) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2
  rw [A.uform]
  simp only [srZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sr2GI_A]
  field_simp
  ring

/-- `a = U(Hst, Z)/U(Hst, Hst) = g₂ δ/(hform T₁)` (both sides `0` if `hform = 0`). -/
theorem Sr2GIAt.a_eq (A : Sr2GIAt s t e S T E δ) :
    srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) =
      sr2GI_g2f S T E * δ / (sr2GI_hf S T E * T 1) := by
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 2
  rw [A.uHZ, A.uHH, div_div_div_cancel_right₀ (by positivity)]

/-- `Pst = Z − a·Hst`. -/
noncomputable def sr2GI_Pst (s t : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ := fun i =>
  srZ i - srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) *
    sr2GI_Hst t i

theorem sr2GI_perp_gen (s t : Fin 3 → ℝ) (e : ℝ)
    (hh : srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) ≠ 0) :
    srUForm s t e (sr2GI_Hst t) (sr2GI_Pst s t e) = 0 := by
  have : sr2GI_Pst s t e = fun i => 1 * srZ i +
      (-(srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t))) *
        sr2GI_Hst t i := by
    funext i; unfold sr2GI_Pst; ring
  rw [this, srUForm_add_right, srUForm_smul_right, srUForm_smul_right]
  field_simp
  ring

theorem sr2GI_PP_gen (s t : Fin 3 → ℝ) (e : ℝ)
    (hh : srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) ≠ 0) :
    srUForm s t e (sr2GI_Pst s t e) (sr2GI_Pst s t e) =
      srUForm s t e srZ srZ -
        (srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t)) ^ 2 *
          srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) := by
  set a := srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t)
  have hP : sr2GI_Pst s t e = fun i => 1 * srZ i + (-a) * sr2GI_Hst t i := by
    funext i; unfold sr2GI_Pst; ring
  have hperp := sr2GI_perp_gen s t e hh
  rw [hP] at hperp ⊢
  rw [srUForm_add_left, srUForm_smul_left, srUForm_smul_left, hperp,
    srUForm_add_right, srUForm_smul_right, srUForm_smul_right,
    srUForm_symm s t e srZ (sr2GI_Hst t)]
  have : a * srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) = srUForm s t e (sr2GI_Hst t) srZ := by
    simp only [a]; field_simp
  linear_combination a * this

theorem sr2GI_betaP (s t : Fin 3 → ℝ) (e : ℝ) (i : Fin 3) :
    srBeta t (sr2GI_Pst s t e) i = srBeta t srZ i -
      srUForm s t e (sr2GI_Hst t) srZ / srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) *
        srBeta t (sr2GI_Hst t) i := by
  unfold sr2GI_Pst srBeta; ring

/-! ## The ratios of `gs` at `z = C.zpt u` -/

theorem sr2GI_mem_pos {I : SrIval} {x : ℝ} (h : I.mem x) (hlo : 0 < I.lo) : 0 < x := by
  have h1 := h.1
  have hT := srTick_real_pos
  have : (0 : ℝ) < x * (srTick : ℝ) := lt_of_lt_of_le (by exact_mod_cast hlo) h1
  exact pos_of_mul_pos_left this hT.le

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

section AtZ

variable (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
include hwf hgs hz0 hz1 hz2

/-- Group 5: `h = U(Hst, Hst)/G`. -/
theorem sr2GI_g5_h :
    Sr2Cap.gRat (gs.getD 5 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) /
        (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
          sr2GI_t (C.zpt u) 2) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 5 0 (by norm_num), A.uHH]
  show Ck.E.eval _ Sr2Cap.fH / Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 16 Sr2Cap.fE)
    (Sr2Cap.eSq Sr2Cap.fa1)) = _
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.Epos
  sr2GI_ev
  rw [A.he, A.ht, A.ht, A.ht]
  unfold sr2GI_hf sr2GI_A
  field_simp

/-- Group 6: `gRat₆ 0 = U(Z, Z)/G`. -/
theorem sr2GI_g6_ZZ :
    Sr2Cap.gRat (gs.getD 6 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u)) srZ srZ /
        (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
          sr2GI_t (C.zpt u) 2) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 6 0 (by norm_num), A.uZZ]
  show Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSq Sr2Cap.fDelta) Sr2Cap.fA1) /
    Ck.E.eval _ (Sr2Cap.eMul (Sr2Cap.eSc 4 (Sr2Cap.eMul Sr2Cap.fE Sr2Cap.fTriples)) Sr2Cap.fa1) = _
  have := A.δpos; have := A.Tpos 0; have := A.Tpos 1; have := A.Tpos 2; have := A.Epos
  sr2GI_ev
  rw [A.he, A.ht, A.ht, A.ht]
  unfold sr2GI_A
  field_simp

/-- Group 7: `gRat₇ 0 = a = U(Hst, Z)/U(Hst, Hst)`. -/
theorem sr2GI_g7_a :
    Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Hst (sr2GI_t (C.zpt u))) srZ /
        srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) := by
  have A := sr2GI_at _ hz0 hz1 hz2
  rw [sr2GI_gRat hwf hgs 7 0 (by norm_num), A.a_eq]
  show Ck.E.eval _ (Sr2Cap.eMul Sr2Cap.fG2 Sr2Cap.fDelta) /
    Ck.E.eval _ (Sr2Cap.eMul Sr2Cap.fH (Sr2Cap.fT 1)) = _
  sr2GI_ev
  unfold sr2GI_g2f sr2GI_hf sr2GI_A
  congr 1 <;> ring

/-- `R = gRat₆ 0 − gRat₇ 0² · gRat₅ 0 = U(Pst, Pst)/G` (needs `U(Hst, Hst) ≠ 0`). -/
theorem sr2GI_R
    (hh : srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
      (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) ≠ 0) :
    Sr2Cap.gRat (gs.getD 6 (0, [])) C u 0 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 ^ 2 * Sr2Cap.gRat (gs.getD 5 (0, [])) C u 0 =
      srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
          (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u)))
          (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))) /
        (sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
          sr2GI_t (C.zpt u) 2) := by
  rw [sr2GI_g6_ZZ hwf hgs C u hz0 hz1 hz2, sr2GI_g7_a hwf hgs C u hz0 hz1 hz2,
    sr2GI_g5_h hwf hgs C u hz0 hz1 hz2, sr2GI_PP_gen _ _ _ hh]
  ring

/-- `U(Hst, Hst) ≠ 0` from the box (`0 < h.lo`). -/
theorem sr2GI_h_ne {B : Sr2Cap.Box} (hB : Sr2Cap.BoxSem gs C u B) :
    srUForm (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
      (sr2GI_Hst (sr2GI_t (C.zpt u))) (sr2GI_Hst (sr2GI_t (C.zpt u))) ≠ 0 := by
  have hp := sr2GI_mem_pos hB.h hB.pos.2.2.2.1
  rw [sr2GI_g5_h hwf hgs C u hz0 hz1 hz2] at hp
  intro h0; rw [h0, zero_div] at hp; exact lt_irrefl _ hp

/-- The `pd` values of `BoxSem`: `β_i(Pst)`. -/
theorem sr2GI_pd :
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 3 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 * Sr2Cap.gRat (gs.getD 3 (0, [])) C u 0 =
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
        (sr2GI_e (C.zpt u))) 0 ∧
    Sr2Cap.gRat (gs.getD 3 (0, [])) C u 4 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 * Sr2Cap.gRat (gs.getD 3 (0, [])) C u 1 =
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
        (sr2GI_e (C.zpt u))) 1 ∧
    -Sr2Cap.gRat (gs.getD 3 (0, [])) C u 3 -
        Sr2Cap.gRat (gs.getD 7 (0, [])) C u 0 * Sr2Cap.gRat (gs.getD 3 (0, [])) C u 2 =
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_Pst (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
        (sr2GI_e (C.zpt u))) 2 := by
  have A := sr2GI_at _ hz0 hz1 hz2
  have h0 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 0
  have h1 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 1
  have h2 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [sr2GI_g3_pZ0 hwf hgs C u hz0 hz1 hz2, sr2GI_g3_pZ1 hwf hgs C u hz0 hz1 hz2,
    sr2GI_g7_a hwf hgs C u hz0 hz1 hz2, h0, h1, h2, sr2GI_betaP, sr2GI_betaP, sr2GI_betaP,
    A.pZ2]
  exact ⟨rfl, rfl, rfl⟩

end AtZ

end Sr2GIU

end Modular
end APSPResearch
