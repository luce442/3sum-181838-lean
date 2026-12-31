/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapRealBase of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapGeomIdBox
import Submission.Egret.ModSr2CapIvBTan
import Submission.Egret.ModSr2CapSound2Seven
set_option maxHeartbeats 1800000

/-!
# the cap checker cap composition, item 1 (part 1): masses, scales and the tangent box (ModSr2CapRealBase)

Reference: `cap.md` §§2–3. At a point `z` (`z_i > 0`) with scales `τ`:

* `sr2CR_mu z τ` — the Cauchy masses `μ` of the checker's `C` (`sr2GI_mu`), `sr2CR_bs z τ = β₀(μ)`;
* `sr2CR_m z τ du dv = μ + b_*((du/1000)·P_* + (dv/1000)·H_*)` — the first masses of `tangent`;
* `sr2CR_om z τ du dv = 2β(μ)/β(m) − 1` — the vertex scales `ω` (`sr2IvOm` of `tangent`);
* `sr2CR_Cr B du dv` — the value of `tangent`'s new `C` (a function of the box only);
* `sr2CR_Ct a z τ du dv = (V(μ) − J²/Q + 𝒰(μ−m, μ−m))/(G b_*²)` — the true `C`.

Main facts: `sr2CR_beta_m` (`β(m)/b_* = B + δ`), `sr2CR_om_eq` (`ω = sr2IvOm`), `sr2CR_Ct_le`
(`C_true ≤ Cr` for every box with `Sr2GIBoxReal` at `z`), `sr2CR_tan` (what a passing `tangent`
gives in real terms) and the scale lemmas `sr2CR_m_scale`, `sr2CR_I_scale`, `sr2CR_b_scale`.
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap

section Sr2CRBase

/-- The Cauchy masses of the checker's `C`. -/
noncomputable def sr2CR_mu (z : ℕ → ℝ) (τ : Fin 3 → ℝ) : Fin 3 → ℝ := sr2GI_mu (sr2GI_t z) τ

/-- `b_* = β₀(μ)`. -/
noncomputable def sr2CR_bs (z : ℕ → ℝ) (τ : Fin 3 → ℝ) : ℝ := srBeta (sr2GI_t z) (sr2CR_mu z τ) 0

/-- The first masses `m = μ + b_*((du/1000)·P_* + (dv/1000)·H_*)` of `tangent`. -/
noncomputable def sr2CR_m (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) : Fin 3 → ℝ := fun i =>
  sr2CR_mu z τ i + sr2CR_bs z τ * ((du : ℝ) / 1000 * sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) i +
    (dv : ℝ) / 1000 * sr2GI_Hst (sr2GI_t z) i)

/-- The vertex scales `ω = 2β(μ)/β(m) − 1`. -/
noncomputable def sr2CR_om (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) : Fin 3 → ℝ := fun i =>
  2 * srBeta (sr2GI_t z) (sr2CR_mu z τ) i / srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i - 1

/-- The new `C` of `tangent` (a point; its value). -/
noncomputable def sr2CR_Cr (B : Box) (du dv : ℤ) : ℝ :=
  (upper (add (add B.C (mul (sq (ofQ du 1000)) B.R)) (mul (sq (ofQ dv 1000)) B.h))).loVal

/-- The true `C = (V(μ) − J²/Q + 𝒰(μ−m, μ−m))/(G b_*²)`. -/
noncomputable def sr2CR_Ct (a : IncAxes) (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) : ℝ :=
  (srV (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2CR_mu z τ) -
      sr2GI_J a (sr2GI_s z) ^ 2 / sr2GI_Q a (sr2GI_mu (sr2GI_t z) τ) +
      srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)
        (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)) /
    (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2)

theorem sr2CR_bs_pos {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) : 0 < sr2CR_bs z τ :=
  sr2GI_bs_pos (fun k => (sr2GI_at z hz0 hz1 hz2).t_pos k) hτ

theorem sr2CR_mu_pos {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) (k : Fin 3) : 0 < sr2CR_mu z τ k :=
  sr2GI_mu_pos (fun k => (sr2GI_at z hz0 hz1 hz2).t_pos k) hτ k

theorem sr2CR_mu_sum {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) : sr2CR_mu z τ 0 + sr2CR_mu z τ 1 + sr2CR_mu z τ 2 = 1 :=
  sr2GI_mu_sum (fun k => (sr2GI_at z hz0 hz1 hz2).t_pos k) hτ

theorem sr2CR_Hst_sum (t : Fin 3 → ℝ) : sr2GI_Hst t 0 + sr2GI_Hst t 1 + sr2GI_Hst t 2 = 0 := by
  simp only [sr2GI_Hst]; linear_combination t 1 * srHvec_sum

theorem sr2CR_Pst_sum (s t : Fin 3 → ℝ) (e : ℝ) :
    sr2GI_Pst s t e 0 + sr2GI_Pst s t e 1 + sr2GI_Pst s t e 2 = 0 := by
  simp only [sr2GI_Pst]
  linear_combination srZ_sum - srUForm s t e (sr2GI_Hst t) srZ /
    srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) * sr2CR_Hst_sum t

theorem sr2CR_m_sum {z : ℕ → ℝ} {τ : Fin 3 → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    (hτ : ∀ k, 0 < τ k) (du dv : ℤ) :
    sr2CR_m z τ du dv 0 + sr2CR_m z τ du dv 1 + sr2CR_m z τ du dv 2 = 1 := by
  simp only [sr2CR_m]
  linear_combination sr2CR_mu_sum hz0 hz1 hz2 hτ +
    sr2CR_bs z τ * ((du : ℝ) / 1000) * sr2CR_Pst_sum (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) +
    sr2CR_bs z τ * ((dv : ℝ) / 1000) * sr2CR_Hst_sum (sr2GI_t z)

/-- `β(m)/b_* = β(μ)/b_* + (du/1000)β(P_*) + (dv/1000)β(H_*)` (the tangent's new `B`). -/
theorem sr2CR_beta_m (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) (hbs : sr2CR_bs z τ ≠ 0)
    (i : Fin 3) :
    srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ =
      srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ +
        ((du : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i +
          (dv : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i) := by
  simp only [sr2CR_m, srBeta]
  field_simp
  ring

/-- `ω = 2β(μ)/β(m) − 1 = (B − δ)/(B + δ)` in box units. -/
theorem sr2CR_om_eq (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ) (hbs : sr2CR_bs z τ ≠ 0)
    (hm : ∀ i, srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i ≠ 0) :
    sr2CR_om z τ du dv =
      sr2IvOm (fun i => srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ)
        (sr2IvDel du dv (fun i => srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i)
          (fun i => srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i)) := by
  funext i
  have hb := sr2CR_beta_m z τ du dv hbs i
  have hmi := hm i
  simp only [sr2CR_om, sr2IvOm, sr2IvDel]
  rw [← hb]
  have e1 : srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ -
      ((du : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i +
        (dv : ℝ) / 1000 * srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i) =
      (2 * srBeta (sr2GI_t z) (sr2CR_mu z τ) i - srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i) /
        sr2CR_bs z τ := by
    rw [sub_div, mul_div_assoc, hb]; ring
  rw [e1]
  field_simp

/-- `𝒰(μ − m, μ − m) = b_*²((du/1000)²𝒰(P_*,P_*) + (dv/1000)²𝒰(H_*,H_*))` (by `𝒰(H_*,P_*) = 0`). -/
theorem sr2CR_U_dm (z : ℕ → ℝ) (τ : Fin 3 → ℝ) (du dv : ℤ)
    (hperp : srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z))
      (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) = 0) :
    srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)
        (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i) =
      sr2CR_bs z τ ^ 2 * (((du : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z))
            (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) +
        ((dv : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z)) (sr2GI_Hst (sr2GI_t z))) := by
  set s := sr2GI_s z
  set t := sr2GI_t z
  set e := sr2GI_e z
  set P := sr2GI_Pst s t e
  set H := sr2GI_Hst t
  set k1 := -(sr2CR_bs z τ * ((du : ℝ) / 1000))
  set k2 := -(sr2CR_bs z τ * ((dv : ℝ) / 1000))
  have hd : (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i) =
      fun i => (fun j => k1 * P j) i + (fun j => k2 * H j) i := by
    funext i; simp only [sr2CR_m, k1, k2, P, H, s, t, e]; ring
  have hperp' : srUForm s t e P H = 0 := by rw [srUForm_symm]; exact hperp
  rw [hd, srUForm_add_left, srUForm_add_right, srUForm_add_right]
  simp only [srUForm_smul_left, srUForm_smul_right]
  rw [hperp, hperp']
  simp only [k1, k2]; ring

/-- The value of `tangent`'s new `C` bounds `C + (du/1000)²R + (dv/1000)²h`. -/
theorem sr2CR_Cr_ge (B : Box) (du dv : ℤ) (hCpt : B.C.lo = B.C.hi) (C R hh : ℝ)
    (hC : C ≤ B.C.loVal) (hR : B.R.mem R) (hhh : B.h.mem hh) :
    C + ((du : ℝ) / 1000) ^ 2 * R + ((dv : ℝ) / 1000) ^ 2 * hh ≤ sr2CR_Cr B du dv := by
  have hu := sr2IvB_mem_ofQ (a := du) (b := 1000) (by norm_num)
  have hv := sr2IvB_mem_ofQ (a := dv) (b := 1000) (by norm_num)
  push_cast at hu hv
  have hcap := mem_add (mem_add (sr2IvB_mem_loVal hCpt) (mem_mul (mem_sq hu) hR))
    (mem_mul (mem_sq hv) hhh)
  have := sr2IvB_upper_ge hcap
  unfold sr2CR_Cr
  linarith

/-- The box value `C.loVal` bounds `(V(μ) − J²/Q)/(G b_*²)`. -/
theorem sr2CR_C0_le {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a) :
    (srV (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2CR_mu z τ) -
        sr2GI_J a (sr2GI_s z) ^ 2 / sr2GI_Q a (sr2GI_mu (sr2GI_t z) τ)) /
      (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2) ≤ B.C.loVal := by
  have h := hR.C
  rw [loVal, le_div_iff₀ srTick_real_pos]
  exact h

/-- **The true `C` is below the tangent's `C`** at every box enclosing `z`. -/
theorem sr2CR_Ct_le {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a) (hCpt : B.C.lo = B.C.hi)
    (du dv : ℤ) : sr2CR_Ct a z τ du dv ≤ sr2CR_Cr B du dv := by
  have A := sr2GI_at z hz0 hz1 hz2
  have hG : 0 < sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 := by
    have := A.e_pos; have := A.t_pos 0; have := A.t_pos 1; have := A.t_pos 2; positivity
  have hbs := sr2CR_bs_pos hz0 hz1 hz2 hτ
  have h0 := sr2CR_C0_le hR
  have h1 := sr2CR_Cr_ge B du dv hCpt _ _ _ h0 hR.R hR.h
  refine le_trans (le_of_eq ?_) h1
  unfold sr2CR_Ct
  rw [sr2CR_U_dm z τ du dv hR.perp, add_div]
  have e : sr2CR_bs z τ ^ 2 * (((du : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z))
            (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) +
        ((dv : ℝ) / 1000) ^ 2 *
          srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z)) (sr2GI_Hst (sr2GI_t z))) /
      (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2) =
      ((du : ℝ) / 1000) ^ 2 *
          (srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z))
            (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) /
            (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2)) +
        ((dv : ℝ) / 1000) ^ 2 *
          (srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_Hst (sr2GI_t z)) (sr2GI_Hst (sr2GI_t z)) /
            (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2)) := by
    field_simp
  rw [e]; ring

/-! ## What a passing `tangent` gives -/

theorem sr2CR_tangent_C {box : Box} {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (h : tangent box du dv pts = some (box', pts')) :
    box'.C = upper (add (add box.C (mul (sq (ofQ du 1000)) box.R)) (mul (sq (ofQ dv 1000)) box.h)) := by
  unfold tangent at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨w0, -, w1, -, w2, -, h⟩ := h
  split_ifs at h
  obtain ⟨ys, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rfl

/-- The real content of a passing `tangent` at a box enclosing `z`. -/
theorem sr2CR_tan {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a)
    {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (h : tangent B du dv pts = some (box', pts')) :
    box'.s0 = B.s0 ∧ box'.s1 = B.s1 ∧ box'.s2 = B.s2 ∧ box'.t0 = B.t0 ∧ box'.t1 = B.t1 ∧
    box'.t2 = B.t2 ∧ box'.e = B.e ∧ box'.X = B.X ∧ box'.h = B.h ∧ box'.R = B.R ∧ box'.L = B.L ∧
    box'.hd0 = B.hd0 ∧ box'.hd1 = B.hd1 ∧ box'.hd2 = B.hd2 ∧ box'.pd0 = B.pd0 ∧
    box'.pd1 = B.pd1 ∧ box'.pd2 = B.pd2 ∧
    sr2DSmem box'.B (fun i => srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ) ∧
    (∀ i, 0 < srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i) ∧
    (∀ i, srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i < 2 * srBeta (sr2GI_t z) (sr2CR_mu z τ) i) ∧
    (∀ i, 0 < sr2CR_om z τ du dv i) ∧
    box'.C.lo = box'.C.hi ∧ box'.C.loVal = sr2CR_Cr B du dv ∧
    (∀ xs : List (Fin 3 → ℝ), sr2IvPts pts xs →
      sr2IvPts pts' (xs.map fun x i => x i / sr2CR_om z τ du dv i)) := by
  have hbs := sr2CR_bs_pos hz0 hz1 hz2 hτ
  set Br : Fin 3 → ℝ := fun i => srBeta (sr2GI_t z) (sr2CR_mu z τ) i / sr2CR_bs z τ with hBr
  set pd : Fin 3 → ℝ := fun i =>
    srBeta (sr2GI_t z) (sr2GI_Pst (sr2GI_s z) (sr2GI_t z) (sr2GI_e z)) i with hpd
  set hd : Fin 3 → ℝ := fun i => srBeta (sr2GI_t z) (sr2GI_Hst (sr2GI_t z)) i with hhd
  have hB : sr2DSmem B.B Br := by
    have e0 : sr2CR_bs z τ = srBeta (sr2GI_t z) (sr2GI_mu (sr2GI_t z) τ) 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · show B.B0.mem (Br 0); simp only [hBr, e0]; exact hR.B0
    · show B.B1.mem (Br 1); simp only [hBr, e0]; exact hR.B1
    · show B.B2.mem (Br 2); simp only [hBr, e0]; exact hR.B2
  have hP : sr2DSmem B.pd pd := ⟨hR.pd0, hR.pd1, hR.pd2⟩
  have hH : sr2DSmem B.hd hd := ⟨hR.hd0, hR.hd1, hR.hd2⟩
  obtain ⟨⟨B0, B1, B2, cap, rfl⟩, hBm, hBp, hom, -, -, hpts⟩ := sr2IvB_tangent h Br pd hd hB hP hH
  have hbm : ∀ i, Br i + sr2IvDel du dv pd hd i =
      srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ := by
    intro i; rw [sr2CR_beta_m z τ du dv hbs.ne' i]; simp only [hBr, sr2IvDel, hpd, hhd]
  have hmpos : ∀ i, 0 < srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i := by
    intro i
    have := hBp i; rw [hbm] at this
    exact (div_pos_iff_of_pos_right hbs).mp this
  have homeq : sr2CR_om z τ du dv = sr2IvOm Br (sr2IvDel du dv pd hd) :=
    sr2CR_om_eq z τ du dv hbs.ne' fun i => (hmpos i).ne'
  have hCeq := sr2CR_tangent_C h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, hmpos, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun i => srBeta (sr2GI_t z) (sr2CR_m z τ du dv) i / sr2CR_bs z τ) =
        fun i => Br i + sr2IvDel du dv pd hd i := funext fun i => (hbm i).symm
    rw [e]; exact hBm
  · intro i
    have h1 := hom i
    rw [← homeq] at h1
    simp only [sr2CR_om] at h1
    have h2 := hmpos i
    rw [sub_pos, one_lt_div h2] at h1
    exact h1
  · intro i; rw [homeq]; exact hom i
  · simp only at hCeq; rw [hCeq]; rfl
  · simp only at hCeq; rw [hCeq]; rfl
  · intro xs hxs; rw [homeq]; exact hpts xs hxs

/-! ## Scale invariance of the angular data -/

theorem sr2CR_m_scale (s : Fin 3 → ℝ) (hs1 : 0 < s 1) :
    sr2CS2_m (fun a => s a / s 1) = sr2CS2_m s / s 1 := by
  simp only [sr2CS2_m]
  rw [min_div_div_right hs1.le]
  field_simp

theorem sr2CR_I_scale (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_I (fun a => s a / s 1) = sr2CS2_I s := by
  simp only [sr2CS2_I]
  rw [sr2CR_m_scale s hs1]
  congr 2
  field_simp

theorem sr2CR_b_scale (s : Fin 3 → ℝ) (f : ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_b (fun a => s a / s 1) f = sr2CS2_b s f := by
  simp only [sr2CS2_b, sr2CR_I_scale s hs1 hm]

theorem sr2CR_Is_scale (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_Is (fun a => s a / s 1) = sr2CS2_Is s := by
  have h0 : sr2CS2_m s ≤ s 0 - 724 / 1000 * s 1 := by
    have := min_le_left (s 0) (s 2); simp only [sr2CS2_m]; linarith
  have h2 : sr2CS2_m s ≤ s 2 - 724 / 1000 * s 1 := by
    have := min_le_right (s 0) (s 2); simp only [sr2CS2_m]; linarith
  have hS : 0 < s 0 + s 2 - 724 / 1000 * s 1 := by linarith
  simp only [sr2CS2_Is]
  congr 2
  field_simp

theorem sr2CR_Ip_scale (k : Bool) (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_Ip k (fun a => s a / s 1) = sr2CS2_Ip k s := by
  cases k
  · exact sr2CR_I_scale s hs1 hm
  · exact sr2CR_Is_scale s hs1 hm

theorem sr2CR_bp_scale (k : Bool) (s : Fin 3 → ℝ) (f : ℝ) (hs1 : 0 < s 1) (hm : 0 < sr2CS2_m s) :
    sr2CS2_bp k (fun a => s a / s 1) f = sr2CS2_bp k s f := by
  simp only [sr2CS2_bp, sr2CR_Ip_scale k s hs1 hm]

end Sr2CRBase

end Modular
end APSPResearch
