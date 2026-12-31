/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapGeomIdBox of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapGeomIdC
set_option maxHeartbeats 1800000

/-!
# the cap checker box ↔ geometry identities, part 5: the real box (ModSr2CapGeomIdBox)

`sr2GI_box`: from `BoxSem gs C u B` (what `boxAt_sound` gives) at a point `z = C.zpt u` with
positive coordinates, every field of `B` encloses the actual geometric quantity of cap.md §§2–3
(actual units, `s = sr2GI_s z`, `e = Σ s − 2`, `t = 2s − e`, `G = e t₀ t₁ t₂`,
`μ = sr2GI_mu t τ`, `b_* = β₀(μ)`, `Hst = t₁·H`, `Pst = Z − a·Hst`); see `Sr2GIBoxReal`.
-/

/-!
# STATUS (the cap checker box ↔ geometry identities, files ModSr2CapGeomId, …IdA, …IdU, …IdC, …IdBox)

All five files build with `lake build`; no sorry/axiom/native_decide; axioms of `sr2GI_box` are
propext, Classical.choice, Quot.sound. Every identity was first checked with exact fractions
(random points, independent atoms) before being proved.

**Proved.** At `z = C.zpt u` with `z₀, z₁, z₂ > 0`, for `gs = attachB (formGroups ax τ₀ τ₁ τ₂) bs`
with `groupsWF gs`:
* `sr2GI_gRat` (any group), `sr2GI_at` (`s = S/δ`, `t = T/δ`, `e = E/δ`, positivity);
* groups 1–4: `sr2GI_g1(_beta)`, `sr2GI_g2_s/_e/_t/_X`, `sr2GI_g3_hd`, `sr2GI_g3_pZ0/1`,
  `sr2GI_g4_L`; masses `sr2GI_mu_pos/_sum`, `sr2GI_beta_mu/_ratio`, `sr2GI_bs_pos`;
* groups 5–7: `sr2GI_g5_h`, `sr2GI_g6_ZZ`, `sr2GI_g7_a`, `sr2GI_R`, `sr2GI_pd`, `sr2GI_h_ne`,
  `sr2GI_perp_gen`;
* group 0: `sr2GI_g0_C` (equality), `Sr2GIAt.J_eq` (`fJ = 2cδJ`), `sr2GI_J_nonneg`;
* `sr2GI_box`: all box fields enclose the real quantities (`Sr2GIBoxReal`);
  `sr2GI_tau_pos`, `sr2GI_g_pos` from `formsOK`; `sr2GI_s_smul` (scale invariance).

**Remaining.** Nothing for the identities themselves. The consumer (CapSound2 composition) must
supply `Sr2GIAxes ax a` for each tree (rational `IncAxes` = integer axes / `c`) and the point
`u` with `C.zpt u` proportional to the simplex point of the actual triangle.

**Pitfalls.** `Ck.E.eval` of a form: use `show` with the explicit `Sr2Cap.e*` tree, then the
`sr2GI_ev` simp macro (atoms `sr2GI_S/T/E/D`). Do not open `Sr2Cap` (its `fS, fDelta, fE, fT, fJ`
clash with ModPrice's). Field names of `Sr2GIBoxReal`: `eE` (not `e`).
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GIBox

/-- The fields of a box enclose the geometric quantities (`SrIval.mem`, ticks `10¹⁴`). -/
structure Sr2GIBoxReal (B : Sr2Cap.Box) (s t : Fin 3 → ℝ) (e : ℝ) (τ : Fin 3 → ℝ)
    (a : IncAxes) : Prop where
  s0 : B.s0.mem (s 0 / s 1)
  s2 : B.s2.mem (s 2 / s 1)
  eE : B.e.mem (e / s 1)
  t0 : B.t0.mem (t 0 / s 1)
  t1 : B.t1.mem (t 1 / s 1)
  t2 : B.t2.mem (t 2 / s 1)
  X : B.X.mem ((s 0 - s 2) / s 1)
  B0 : B.B0.mem (srBeta t (sr2GI_mu t τ) 0 / srBeta t (sr2GI_mu t τ) 0)
  B1 : B.B1.mem (srBeta t (sr2GI_mu t τ) 1 / srBeta t (sr2GI_mu t τ) 0)
  B2 : B.B2.mem (srBeta t (sr2GI_mu t τ) 2 / srBeta t (sr2GI_mu t τ) 0)
  hd0 : B.hd0.mem (srBeta t (sr2GI_Hst t) 0)
  hd1 : B.hd1.mem (srBeta t (sr2GI_Hst t) 1)
  hd2 : B.hd2.mem (srBeta t (sr2GI_Hst t) 2)
  pd0 : B.pd0.mem (srBeta t (sr2GI_Pst s t e) 0)
  pd1 : B.pd1.mem (srBeta t (sr2GI_Pst s t e) 1)
  pd2 : B.pd2.mem (srBeta t (sr2GI_Pst s t e) 2)
  h : B.h.mem (srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) / (e * t 0 * t 1 * t 2))
  R : B.R.mem (srUForm s t e (sr2GI_Pst s t e) (sr2GI_Pst s t e) / (e * t 0 * t 1 * t 2))
  L : B.L.mem (e * t 0 * t 1 * t 2 / s 1 ^ 2)
  C : (srV s t e (sr2GI_mu t τ) - sr2GI_J a s ^ 2 / sr2GI_Q a (sr2GI_mu t τ)) /
      (e * t 0 * t 1 * t 2 * srBeta t (sr2GI_mu t τ) 0 ^ 2) * (srTick : ℝ) ≤ B.C.lo
  hH : srUForm s t e (sr2GI_Hst t) (sr2GI_Hst t) ≠ 0
  perp : srUForm s t e (sr2GI_Hst t) (sr2GI_Pst s t e) = 0

variable {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)} {bs : List (List ℕ)}

/-- Scale invariance of the upper sides (`fs` is homogeneous of degree 0). -/
theorem sr2GI_s_smul (z : ℕ → ℝ) (κ : ℝ) (hκ : 0 < κ) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hz2 : 0 < z 2) : sr2GI_s (fun i => κ * z i) = sr2GI_s z := by
  funext k
  have hD : 0 < (z 1 + z 2) * (z 0 + z 2) * (z 0 + z 1) := by positivity
  simp only [sr2GI_s_eq, sr2GI_S_eq, sr2GI_D_eq]
  field_simp

/-- `formsOK` gives positive scales. -/
theorem sr2GI_tau_pos (hok : Sr2Cap.formsOK ax τ0 τ1 τ2 = true) :
    ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k := by
  simp only [Sr2Cap.formsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h0 : (0 : ℝ) < τ0 := by exact_mod_cast hok.1.1.1.1.2
  have h1 : (0 : ℝ) < τ1 := by exact_mod_cast hok.1.1.1.2
  have h2 : (0 : ℝ) < τ2 := by exact_mod_cast hok.1.1.2
  intro k; fin_cases k
  exacts [h0, h1, h2]

/-- `formsOK` gives positive auxiliary weights `g = (a.t, a.q, a.p)`. -/
theorem sr2GI_g_pos {a : IncAxes} (hok : Sr2Cap.formsOK ax τ0 τ1 τ2 = true)
    (hax : Sr2GIAxes ax a) : ∀ k, 0 < sr2GI_g a k := by
  simp only [Sr2Cap.formsOK, Sr2Cap.Axes.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hr0⟩, hdm⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨hc, -, -, hr, hm, hd', -⟩ := hax
  have e1 : (0 : ℝ) < ax.d := by exact_mod_cast hd
  have e2 : (0 : ℝ) < ax.r := by exact_mod_cast hr0
  have e3 : (ax.d : ℝ) < ax.m := by exact_mod_cast hdm
  intro k; fin_cases k <;>
  · simp only [sr2GI_g, IncAxes.t, IncAxes.q, IncAxes.p, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    simp only [hr, hm, hd']
    have k0 := div_pos e2 hc
    have k1 := div_pos (sub_pos.mpr e3) hc
    rw [sub_div] at k1
    have k2 := div_pos (by linarith : (0 : ℝ) < ax.m) hc
    have k3 := div_pos e1 hc
    linarith

/-- **The real box.** -/
theorem sr2GI_box (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (C : Sr2Cap.Cone3)
    (u : ℕ → ℝ) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2)
    {B : Sr2Cap.Box} (hB : Sr2Cap.BoxSem gs C u B) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) (hg : ∀ k, 0 < sr2GI_g a k) :
    Sr2GIBoxReal B (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
      (sr2GI_tau τ0 τ1 τ2) a := by
  have A := sr2GI_at _ hz0 hz1 hz2
  have ht := fun k => A.t_pos k
  have hh := sr2GI_h_ne hwf hgs C u hz0 hz1 hz2 hB
  obtain ⟨p0, p1, p2⟩ := sr2GI_pd hwf hgs C u hz0 hz1 hz2
  have g20 := sr2GI_g2_s hwf hgs C u hz0 hz1 hz2 0
  have g22 := sr2GI_g2_s hwf hgs C u hz0 hz1 hz2 2
  have gt0 := sr2GI_g2_t hwf hgs C u hz0 hz1 hz2 0
  have gt1 := sr2GI_g2_t hwf hgs C u hz0 hz1 hz2 1
  have gt2 := sr2GI_g2_t hwf hgs C u hz0 hz1 hz2 2
  have gh0 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 0
  have gh1 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 1
  have gh2 := sr2GI_g3_hd hwf hgs C u hz0 hz1 hz2 2
  have gb0 := sr2GI_g1_beta hwf hgs C u hτ ht 0
  have gb1 := sr2GI_g1_beta hwf hgs C u hτ ht 1
  have gb2 := sr2GI_g1_beta hwf hgs C u hτ ht 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at g20 g22 gt0 gt1 gt2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at gh0 gh1 gh2 gb0 gb1 gb2
  have hC := hB.C_ge
  rw [sr2GI_g0_C hwf hgs C u hz0 hz1 hz2 a hax hτ hg] at hC
  refine
    { s0 := g20 ▸ hB.s0, s2 := g22 ▸ hB.s2,
      eE := sr2GI_g2_e hwf hgs C u hz0 hz1 hz2 ▸ hB.e,
      t0 := gt0 ▸ hB.t0, t1 := gt1 ▸ hB.t1, t2 := gt2 ▸ hB.t2,
      X := sr2GI_g2_X hwf hgs C u hz0 hz1 hz2 ▸ hB.X,
      B0 := gb0 ▸ hB.B0, B1 := gb1 ▸ hB.B1, B2 := gb2 ▸ hB.B2,
      hd0 := gh0 ▸ hB.hd0, hd1 := gh1 ▸ hB.hd1, hd2 := gh2 ▸ hB.hd2,
      pd0 := p0 ▸ hB.pd0, pd1 := p1 ▸ hB.pd1, pd2 := p2 ▸ hB.pd2,
      h := sr2GI_g5_h hwf hgs C u hz0 hz1 hz2 ▸ hB.h,
      R := sr2GI_R hwf hgs C u hz0 hz1 hz2 hh ▸ hB.R,
      L := sr2GI_g4_L hwf hgs C u hz0 hz1 hz2 ▸ hB.L,
      C := hC, hH := hh, perp := sr2GI_perp_gen _ _ _ hh }

end Sr2GIBox

end Modular
end APSPResearch
