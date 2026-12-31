/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapFinalMix of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapFinalOrd
import Submission.Egret.ModSr2CapFinalMono
import Submission.Egret.ModSr2CapReal
import Submission.Egret.ModSr2CapBoostPoint
set_option maxHeartbeats 1800000

/-!
# the cap checker cap final (part 6): the sector cover gives the mixed point certificate (ModSr2CapFinalMix)

At a positive point `z` where every simplex direction lies in the hull of a certified group at a
node containing `z` (`sr2CF_cover`), assemble `Sr2CapPtMix a z` with one `Cr = max 0 C_true`:

* the head (masses, `b_*`, `C_true ≤ Cr`) from CapReal's `sr2CR_ptMix_box` at one node box whose
  `tangent` passes (any certified group provides it, `sr2CF_check_tan`);
* for each loss direction `x` (`ℓ = ω·x` on the simplex), the group covering `ℓ`:
  plain groups by `sr2CR_path`, radial groups by the hypothesis `Sr2CFRadialOK` (CapBoost); both at
  `Cr_box = sr2CR_Cr B du dv ≥ Cr` (`sr2CR_Cr_box`), lowered to `Cr` by `sr2CFM_path*`;
* then `sr2Bst_point` gives `Sr2CFPtOK`.

`sr2CF_coverOK`: `CapTreeCert … → Sr2GIAxes ax a → a.Valid → Sr2CFRadialOK … → Sr2CFCoverOK`.
`sr2CF_tree_priceOK_rad`: the same into `Sr2PriceOK a`.
-/

namespace APSPResearch
namespace Modular

open Classical Sr2Cap

section Sr2CFMixSec

theorem sr2CF_zpt_succ2 (C : Cone3) (u : ℕ → ℝ) (k : ℕ) : C.zpt u (k + 2) = C.zpt u 2 := by
  simp [Cone3.zpt, Ck.zr, Cone3.toCk, Vx.get]

/-- Two cone points agreeing on the three coordinates are equal as functions. -/
theorem sr2CF_zpt_ext {C C' : Cone3} {u u' : ℕ → ℝ} (h0 : C.zpt u 0 = C'.zpt u' 0)
    (h1 : C.zpt u 1 = C'.zpt u' 1) (h2 : C.zpt u 2 = C'.zpt u' 2) : C.zpt u = C'.zpt u' := by
  funext k
  rcases k with _ | _ | k
  · exact h0
  · exact h1
  · rw [sr2CF_zpt_succ2, sr2CF_zpt_succ2]; exact h2

/-- A passing group check passes `tangent` at its box. -/
theorem sr2CF_check_tan {st : Settings} {B : Box} {side a b u : ℕ} {g : GTrace}
    (h : checkGroup st B side a b u g = true) :
    ∃ box' pts', tangent B st.du st.dv (region st.cuts (1 - 2 * (side : ℤ)) a b) =
      some (box', pts') := by
  unfold checkGroup at h
  cases ht : tangent B st.du st.dv (region st.cuts (1 - 2 * (side : ℤ)) a b) with
  | none => simp [ht] at h
  | some q => exact ⟨q.1, q.2, rfl⟩

/-- **Radial groups (CapBoost's per-group fact)**, in the shape of `sr2CR_path`: a radial group
certified at a node box gives the boosted path certificate at `Cr_box`. -/
def Sr2CFRadialOK (gs : List (ℕ × List FT)) (st : Settings) (τ0 τ1 τ2 : ℤ) : Prop :=
  ∀ (C : Cone3) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) → 0 < C.zpt u 0 → 0 < C.zpt u 1 → 0 < C.zpt u 2 →
  ∀ (B : Box), boxAt gs C = some B → ∀ (side a' b' un : ℕ), (side = 0 ∨ side = 1) →
  ∀ (gu gz : ℤ) (t1 t2 : Trace), checkGroup st B side a' b' un (.radial gu gz t1 t2) = true →
  ∀ x : Fin 3 → ℝ, sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i) →
    Sr2CapPathBoostReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
      (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) x (sr2GI_e (C.zpt u))
      (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) (sr2CR_Cr B st.du st.dv)

set_option maxHeartbeats 3200000 in
/-- **The cover fact of one tree** from CapReal, CapBoost (`sr2Bst_point`) and the radial
per-group fact. -/
theorem sr2CF_coverOK {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel) (a : IncAxes)
    (hax : Sr2GIAxes ax a) (ha : a.Valid) (hrad : Sr2CFRadialOK gs st τ0 τ1 τ2) :
    Sr2CFCoverOK gs st a := by
  intro z₀ z₁ z₂ hz₀ hz₁ hz₂ hcov
  obtain ⟨hok, hwf, ⟨bs, hgs⟩, hcutsB, -⟩ := hcert
  have hlen := (sr2CF_cuts_real hcutsB).1
  -- a base node: the group covering `e₀`
  obtain ⟨C0, u0, B0, side0, it0, hu0, e0, e1, e2, hB0, ⟨g0, hchk0⟩, -, -⟩ :=
    hcov ![1, 0, 0] (by intro i; fin_cases i <;> simp) (by simp)
  have p0 : 0 < C0.zpt u0 0 := e0 ▸ hz₀
  have p1 : 0 < C0.zpt u0 1 := e1 ▸ hz₁
  have p2 : 0 < C0.zpt u0 2 := e2 ▸ hz₂
  obtain ⟨box', pts', htan⟩ := sr2CF_check_tan hchk0
  obtain ⟨hS0, hR0⟩ := sr2CR_boxReal hwf hgs hok a hax C0 u0 hu0 p0 p1 p2 hB0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hom, -⟩ :=
    sr2CR_tan p0 p1 p2 (sr2GI_tau_pos hok) hR0 htan
  have hh : 0 ≤ sr2CS2_h (sr2GI_s (C0.zpt u0)) (sr2GI_t (C0.zpt u0)) (sr2GI_e (C0.zpt u0)) :=
    (sr2GI_mem_pos hR0.h hS0.pos.2.2.2.1).le
  have A := sr2GI_at _ p0 p1 p2
  have hG : 0 ≤ sr2CS2_G (sr2GI_t (C0.zpt u0)) (sr2GI_e (C0.zpt u0)) := by
    have := A.e_pos; have := A.t_pos 0; have := A.t_pos 1; have := A.t_pos 2
    unfold sr2CS2_G; positivity
  have hmix := sr2CR_ptMix_box hwf hgs hok a hax C0 u0 hu0 p0 p1 p2 hB0 htan
    (Cr := max 0 (sr2CR_Ct a (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv))
    (le_max_right _ _) (le_max_left _ _) (by
      intro x hx0 hx1
      have hℓ0 : ∀ i, 0 ≤ sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i :=
        fun i => mul_nonneg (hom i).le (hx0 i)
      have hℓ1 : sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv 0 * x 0 +
          sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv 1 * x 1 +
          sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv 2 * x 2 = 1 := by
        simpa [Fin.sum_univ_three] using hx1
      obtain ⟨C, u, B, side, it, hu, f0, f1, f2, hB, ⟨g, hchk⟩, hside, hhull⟩ :=
        hcov (fun i => sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i) hℓ0 hℓ1
      have q0 : 0 < C.zpt u 0 := f0 ▸ hz₀
      have q1 : 0 < C.zpt u 1 := f1 ▸ hz₁
      have q2 : 0 < C.zpt u 2 := f2 ▸ hz₂
      have hzf : C.zpt u = C0.zpt u0 :=
        sr2CF_zpt_ext (f0.trans e0.symm) (f1.trans e1.symm) (f2.trans e2.symm)
      have hside' : side = 0 ∨ side = 1 := by omega
      obtain ⟨hCt, hCr0⟩ := sr2CR_Cr_box hwf hgs hok a hax C u hu q0 q1 q2 hB st.du st.dv
      rw [hzf] at hCt
      have hle : max 0 (sr2CR_Ct a (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) ≤
          sr2CR_Cr B st.du st.dv := max_le hCr0.le hCt
      have hx' : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) it.a it.b)
          (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i) := by
        rw [hzf]; exact hhull
      cases g with
      | plain tr =>
        left
        have hp := sr2CR_path hwf hgs hok a hax C u hu q0 q1 q2 hB st hlen side it.a it.b it.u
          hside' tr hchk x hx'
        rw [hzf] at hp
        exact sr2CFM_pathOrd hh hG (le_max_left _ _) hle hp
      | radial gu gz t1 t2 =>
        right
        have hp := hrad C u hu q0 q1 q2 B hB side it.a it.b it.u hside' gu gz t1 t2 hchk x hx'
        rw [hzf] at hp
        exact sr2CFM_pathBoost hh hG (le_max_left _ _) hle hp)
  rw [e0, e1, e2] at hmix
  intro Z f₁ f₂ f₀
  exact sr2Bst_point a (zb_axes_facts a ha) Z z₀ z₁ z₂ hz₀ hz₁ hz₂ f₁ f₂ f₀ hmix

end Sr2CFMixSec

end Modular
end APSPResearch
