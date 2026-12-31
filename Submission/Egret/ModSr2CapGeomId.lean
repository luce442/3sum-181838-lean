/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapGeomId of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapFormsSound
import Submission.Egret.ModSrContactChart
set_option maxHeartbeats 1800000

/-!
# the cap checker box ↔ geometry identities, part 1 (ModSr2CapGeomId)

Reference: `cap.md` §§1–3, §7; the forms of `formGroups`
(ModSr2CapForms) and `BoxSem` / `boxAt_sound` (ModSr2CapFormsSound).

* `sr2GI_form`, `sr2GI_gRat`: for `gs = attachB (formGroups ax τ₀ τ₁ τ₂) bs` with
  `groupsWF gs`, the ratio `gRat (gs.getD i (0, [])) C u k` is the quotient of the actual forms
  of `formGroups` at `z = C.zpt u`.
* Atoms at a point `z : ℕ → ℝ`: `sr2GI_S z i = S_i(z)`, `sr2GI_T z i = T_i(z)`, `sr2GI_E z = E(z)`,
  `sr2GI_D z = δ(z)` (the checker's forms evaluated at `z`).
* `Sr2GIAt s t e S T E δ`: the abstract relation `s = S/δ`, `t = T/δ`, `e = E/δ`, `T = 2S − E`,
  `ΣS − E = 2δ` (all atoms positive), and `sr2GI_at`: it holds at every `z > 0` for the
  contact-era `s_i = fs z₀ z₁ z₂ z_i`, `e = Σ s − 2`, `t_i = 2 s_i − e`.
* Identities of groups 1, 2, 4 (scales `B_i`, upper sides, `e`, `t`, `X`, `L`) and the mass
  facts for `μ_k ∝ t_k (τ_i + τ_j)`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GI

/-! ## §1. Extracting the forms of a group -/

theorem sr2GI_zip_getD_fst {α β : Type} (l : List α) (m : List β)
    (h : (l.zip m).length = l.length) (k : ℕ) (d : α) (b : β) :
    ((l.zip m).getD k (d, b)).1 = l.getD k d := by
  induction l generalizing m k with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b' m =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.zip_cons_cons, List.getD_cons_succ]
        exact ih m (by simpa using h) k

theorem sr2GI_attach_getD (gs0 : List (ℕ × List Ck.E)) (bs : List (List ℕ)) (i : ℕ)
    (h : i < (Sr2Cap.attachB gs0 bs).length) :
    (Sr2Cap.attachB gs0 bs).getD i (0, []) =
      ((gs0.getD i (0, [])).1, List.zip (gs0.getD i (0, [])).2 (bs.getD i [])) := by
  unfold Sr2Cap.attachB at *
  induction gs0 generalizing bs i with
  | nil => simp at h
  | cons g gs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih bs i (by simpa using h)

/-- The `k`-th form of group `i` of `formGroups`. -/
def sr2GI_fg (ax : Sr2Cap.Axes) (τ0 τ1 τ2 : ℤ) (i k : ℕ) : Ck.E :=
  ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2.getD k (Ck.E.const 0)

theorem sr2GI_fg_len (ax : Sr2Cap.Axes) (τ0 τ1 τ2 : ℤ) :
    (Sr2Cap.formGroups ax τ0 τ1 τ2).map (fun g => g.2.length) = [2, 4, 9, 6, 2, 2, 2, 2] := rfl

theorem sr2GI_form {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)}
    {bs : List (List ℕ)} (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (i k : ℕ) (hi : i < 8) :
    ((gs.getD i (0, [])).2.getD k (Ck.E.const 0, 0)).1 = sr2GI_fg ax τ0 τ1 τ2 i k := by
  simp only [Sr2Cap.groupsWF, Bool.and_eq_true, beq_iff_eq] at hwf
  obtain ⟨⟨hl, hm⟩, -⟩ := hwf
  have hil : i < gs.length := by rw [hl]; exact hi
  have hg := sr2GI_attach_getD (Sr2Cap.formGroups ax τ0 τ1 τ2) bs i (hgs ▸ hil)
  rw [← hgs] at hg
  rw [hg]
  have hlen : (List.zip ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2 (bs.getD i [])).length =
      ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2.length := by
    have e1 : (gs.map (fun g => g.2.length)).getD i 0 = (gs.getD i (0, [])).2.length := by
      rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getD_eq_getElem _ _ hil]
      simp
    have e2 : ((Sr2Cap.formGroups ax τ0 τ1 τ2).map (fun g => g.2.length)).getD i 0 =
        ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2.length := by
      have hi' : i < (Sr2Cap.formGroups ax τ0 τ1 τ2).length := hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi']
      simp
    rw [hm, hg] at e1
    rw [sr2GI_fg_len] at e2
    rw [← e1, ← e2]
  exact sr2GI_zip_getD_fst _ _ hlen k _ _

/-- `gRat` of a group of `gs` is the quotient of the forms of `formGroups` at `z = C.zpt u`. -/
theorem sr2GI_gRat {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)}
    {bs : List (List ℕ)} (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (i k : ℕ) (hi : i < 8)
    (C : Sr2Cap.Cone3) (u : ℕ → ℝ) :
    Sr2Cap.gRat (gs.getD i (0, [])) C u k =
      (sr2GI_fg ax τ0 τ1 τ2 i (k + 1)).eval (C.zpt u) /
        (sr2GI_fg ax τ0 τ1 τ2 i 0).eval (C.zpt u) := by
  unfold Sr2Cap.gRat Sr2Cap.gDen
  rw [sr2GI_form hwf hgs i (k + 1) hi, sr2GI_form hwf hgs i 0 hi]

/-! ## §2. Atoms at a point -/

/-- `S_i(z) = tot·z_i·(tot − z_i)`. -/
noncomputable def sr2GI_S (z : ℕ → ℝ) (i : Fin 3) : ℝ := (Sr2Cap.fS (i : ℕ)).eval z
/-- `T_i(z) = 2S_i − E`. -/
noncomputable def sr2GI_T (z : ℕ → ℝ) (i : Fin 3) : ℝ := (Sr2Cap.fT (i : ℕ)).eval z
/-- `E(z) = 2 z₀ z₁ z₂`. -/
noncomputable def sr2GI_E (z : ℕ → ℝ) : ℝ := Sr2Cap.fE.eval z
/-- `δ(z) = (tot − z₀)(tot − z₁)(tot − z₂)`. -/
noncomputable def sr2GI_D (z : ℕ → ℝ) : ℝ := Sr2Cap.fDelta.eval z

theorem sr2GI_S_eq (z : ℕ → ℝ) (i : Fin 3) :
    sr2GI_S z i = (z 0 + z 1 + z 2) * z i * (z 0 + z 1 + z 2 - z i) := by
  simp [sr2GI_S, Sr2Cap.fS, Sr2Cap.fTot, Sr2Cap.eMul, Sr2Cap.eSub, Sr2Cap.eSum3, Sr2Cap.eZ,
    Ck.E.eval]

theorem sr2GI_E_eq (z : ℕ → ℝ) : sr2GI_E z = 2 * z 0 * z 1 * z 2 := by
  simp [sr2GI_E, Sr2Cap.fE, Sr2Cap.eMul, Sr2Cap.eSc, Sr2Cap.eZ, Ck.E.eval]

theorem sr2GI_D_eq (z : ℕ → ℝ) :
    sr2GI_D z = (z 1 + z 2) * (z 0 + z 2) * (z 0 + z 1) := by
  simp only [sr2GI_D, Sr2Cap.fDelta, Sr2Cap.fTot, Sr2Cap.eMul, Sr2Cap.eSub, Sr2Cap.eSum3,
    Sr2Cap.eZ, Ck.E.eval]
  ring

theorem sr2GI_T_eq (z : ℕ → ℝ) (i : Fin 3) :
    sr2GI_T z i = 2 * sr2GI_S z i - sr2GI_E z := by
  simp [sr2GI_T, sr2GI_S, sr2GI_E, Sr2Cap.fT, Sr2Cap.eSub, Sr2Cap.eSc, Ck.E.eval]

theorem sr2GI_sum (z : ℕ → ℝ) :
    sr2GI_S z 0 + sr2GI_S z 1 + sr2GI_S z 2 - sr2GI_E z = 2 * sr2GI_D z := by
  simp only [sr2GI_S_eq, sr2GI_E_eq, sr2GI_D_eq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-! ## §3. The abstract relation -/

/-- `s = S/δ`, `t = T/δ`, `e = E/δ` with `T = 2S − E`, `ΣS − E = 2δ` and positive atoms. -/
structure Sr2GIAt (s t : Fin 3 → ℝ) (e : ℝ) (S T : Fin 3 → ℝ) (E δ : ℝ) : Prop where
  δpos : 0 < δ
  Epos : 0 < E
  Spos : ∀ i, 0 < S i
  Tpos : ∀ i, 0 < T i
  hs : ∀ i, s i = S i / δ
  ht : ∀ i, t i = T i / δ
  he : e = E / δ
  hT : ∀ i, T i = 2 * S i - E
  hsum : S 0 + S 1 + S 2 - E = 2 * δ

/-- The contact-era upper sides at `z` (`sr_simplex_facts`). -/
noncomputable def sr2GI_s (z : ℕ → ℝ) : Fin 3 → ℝ :=
  ![fs (z 0) (z 1) (z 2) (z 0), fs (z 0) (z 1) (z 2) (z 1), fs (z 0) (z 1) (z 2) (z 2)]
noncomputable def sr2GI_e (z : ℕ → ℝ) : ℝ := sr2GI_s z 0 + sr2GI_s z 1 + sr2GI_s z 2 - 2
noncomputable def sr2GI_t (z : ℕ → ℝ) : Fin 3 → ℝ := fun k => 2 * sr2GI_s z k - sr2GI_e z

theorem sr2GI_s_eq (z : ℕ → ℝ) (i : Fin 3) : sr2GI_s z i = sr2GI_S z i / sr2GI_D z := by
  have hD : fDelta (z 0) (z 1) (z 2) = sr2GI_D z := by
    rw [sr2GI_D_eq]; unfold fDelta fZ; ring
  fin_cases i <;>
  · simp only [sr2GI_s, fs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    congr 1
    rw [sr2GI_S_eq]; unfold Modular.fS fZ
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    ring

/-- **The relation holds at every positive point.** -/
theorem sr2GI_at (z : ℕ → ℝ) (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) :
    Sr2GIAt (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_S z) (sr2GI_T z) (sr2GI_E z)
      (sr2GI_D z) := by
  have hD : 0 < sr2GI_D z := by rw [sr2GI_D_eq]; positivity
  have hE : 0 < sr2GI_E z := by rw [sr2GI_E_eq]; positivity
  have hS : ∀ i, 0 < sr2GI_S z i := by
    intro i; rw [sr2GI_S_eq]
    fin_cases i <;> simp <;> nlinarith [mul_pos hz0 hz1, mul_pos hz1 hz2, mul_pos hz0 hz2,
      mul_pos (mul_pos hz0 hz1) hz2]
  have hsum := sr2GI_sum z
  have he : sr2GI_e z = sr2GI_E z / sr2GI_D z := by
    unfold sr2GI_e; rw [sr2GI_s_eq, sr2GI_s_eq, sr2GI_s_eq]
    field_simp; linarith
  have hT : ∀ i, sr2GI_T z i = 2 * sr2GI_S z i - sr2GI_E z := sr2GI_T_eq z
  refine ⟨hD, hE, hS, ?_, sr2GI_s_eq z, ?_, he, hT, hsum⟩
  · intro i; rw [hT, sr2GI_S_eq, sr2GI_E_eq]
    fin_cases i <;> simp <;> nlinarith [mul_pos hz0 hz1, mul_pos hz1 hz2, mul_pos hz0 hz2,
      mul_pos (mul_pos hz0 hz1) hz2, mul_pos (mul_pos hz0 hz0) hz1, mul_pos (mul_pos hz0 hz0) hz2,
      mul_pos (mul_pos hz1 hz1) hz0, mul_pos (mul_pos hz1 hz1) hz2,
      mul_pos (mul_pos hz2 hz2) hz0, mul_pos (mul_pos hz2 hz2) hz1]
  · intro i; unfold sr2GI_t; rw [sr2GI_s_eq, he, hT]; field_simp

end Sr2GI

end Modular
end APSPResearch
