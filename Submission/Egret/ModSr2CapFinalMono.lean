/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapFinalMono of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapBoostDefs
set_option maxHeartbeats 1800000

/-!
# the cap checker cap final (part 5): path certificates are antitone in `C` (ModSr2CapFinalMono)

One point `z` collects path certificates from groups at different node boxes, each with its own
upper bound `Cr_box` of the ordinary slack. `Sr2CapPtMix` needs a single `Cr`. All conditions are
affine in `Cr` with the right sign at `Cr = 0` (`h·v₋ ≤ 0 ≤ h·v₊`), or monotone through
`Cr·max 0 (·)`, so a certificate at `Cr` holds at every `Cr' ∈ [0, Cr]`.

* `sr2CFM_excl`: `Sr2CS2Excl … T → T' ≤ T → Sr2CS2Excl … T'`.
* `sr2CFM_ang`, `sr2CFM_ordLeaf`, `sr2CFM_guideLeaf`, `sr2CFM_mainLeaf`, `sr2CFM_path`.
* `sr2CFM_pathOrd`, `sr2CFM_pathBoost`: the two path certificates (`0 ≤ h`, `0 ≤ G`).
-/

namespace APSPResearch
namespace Modular

open Classical Set

section Sr2CFMono

variable {s t m x : Fin 3 → ℝ} {e bs Cr Cr' : ℝ}

theorem sr2CFM_excl {W N w : Fin 3 → ℝ} {T T' : ℝ} (h : Sr2CS2Excl W N w T) (hT : T' ≤ T) :
    Sr2CS2Excl W N w T' := by
  rcases h with h | h
  · exact Or.inl fun y hy hr hc => h y hy hr (hc.trans hT)
  · exact Or.inr fun y hy hr hc => h y hy hr (hc.trans hT)

theorem sr2CFM_maxmul {X : ℝ} (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) : Cr' * max 0 X ≤ Cr * max 0 X :=
  mul_le_mul_of_nonneg_right h1 (le_max_left _ _)

theorem sr2CFM_ang {ε u0 lam v f cr : ℝ} (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr)
    (h : Sr2BstAng s t m x e bs Cr ε u0 lam v f cr) : Sr2BstAng s t m x e bs Cr' ε u0 lam v f cr := by
  obtain ⟨k, c, U, α, d0, hf, hm, hc, hcb, hU, hα0, hα, hpl⟩ := h
  refine ⟨k, c, U, α, d0, hf, hm, hc, hcb, hU, hα0, hα, fun plus => ?_⟩
  obtain ⟨W, θ, hW, hcor, hpos, hex⟩ := hpl plus
  refine ⟨W, θ, hW, hcor, hpos, sr2CFM_excl hex ?_⟩
  simp only [sr2Bst_Tst]
  linarith [sr2CFM_maxmul (X := sr2Bst_AZ s t m x e bs ε u0 lam v +
    θ * sr2Dot (sr2CS2_hv t m bs) x) h0 h1]

/-- The bound (4) is monotone in `Cr` (`u > 0`, `G ≥ 0`). -/
theorem sr2CFM_bound4 {f R G u X Y : ℝ} (hG : 0 ≤ G) (hu : 0 < u) (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr)
    (h : f ≤ G * (R - (Cr * max 0 X + Y) / u)) : f ≤ G * (R - (Cr' * max 0 X + Y) / u) := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hG)
  have : (Cr' * max 0 X + Y) / u ≤ (Cr * max 0 X + Y) / u :=
    div_le_div_of_nonneg_right (by linarith [sr2CFM_maxmul (X := X) h0 h1]) hu.le
  linarith

theorem sr2CFM_ordLeaf {ε u0 lam v : ℝ} (hG : 0 ≤ sr2CS2_G t e) (hu : 0 < u0 + lam * v)
    (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) (h : Sr2BstOrdLeaf s t m x e bs Cr ε u0 lam v) :
    Sr2BstOrdLeaf s t m x e bs Cr' ε u0 lam v := by
  obtain ⟨γ, b2, f, hb2, hb2i, hf, hb4, halt⟩ := h
  refine ⟨γ, b2, f, hb2, hb2i, hf, sr2CFM_bound4 hG hu h0 h1 hb4, ?_⟩
  rcases halt with h | h
  · exact Or.inl h
  · exact Or.inr (sr2CFM_ang h0 h1 h)

theorem sr2CFM_guideLeaf {ε U0 Z v : ℝ} (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr)
    (h : Sr2BstGuideLeaf s t m x e bs Cr ε U0 Z v) : Sr2BstGuideLeaf s t m x e bs Cr' ε U0 Z v := by
  obtain ⟨f, hf, halt⟩ := h
  refine ⟨f, hf, ?_⟩
  rcases halt with h | h
  · exact Or.inl h
  · exact Or.inr (sr2CFM_ang h0 h1 h)

theorem sr2CFM_mainLeaf {ε u0 lam U0 Z v : ℝ} (hG : 0 ≤ sr2CS2_G t e) (hu : 0 < u0 + lam * v)
    (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) (h : Sr2BstMainLeaf s t m x e bs Cr ε u0 lam U0 Z v) :
    Sr2BstMainLeaf s t m x e bs Cr' ε u0 lam U0 Z v := by
  obtain ⟨γ, b2, f, f', cr, hb2, hb2i, hf, hb4, himp, halt⟩ := h
  refine ⟨γ, b2, f, f', cr, hb2, hb2i, hf, sr2CFM_bound4 hG hu h0 h1 hb4, himp, ?_⟩
  rcases halt with h | h
  · exact Or.inl h
  · exact Or.inr (sr2CFM_ang h0 h1 h)

/-- An affine condition `a + C·q ≤ 0` with `a ≤ 0` holds at every `C' ∈ [0, C]`. -/
private theorem sr2CFM_aff {a q : ℝ} (ha : a ≤ 0) (h : a + Cr * q ≤ 0) (h0 : 0 ≤ Cr')
    (h1 : Cr' ≤ Cr) : a + Cr' * q ≤ 0 := by
  rcases le_total 0 q with hq | hq
  · nlinarith
  · nlinarith

/-- The path frame is antitone in `Cr` (`h ≥ 0`), with any leaf transfer valid where `u > 0`. -/
theorem sr2CFM_path {ε u0 lam : ℝ} {Leaf Leaf' : ℝ → Prop} (hh : 0 ≤ sr2CS2_h s t e)
    (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) (hL : ∀ v, 0 < u0 + lam * v → Leaf v → Leaf' v)
    (h : Sr2BstPath s t m x e bs Cr ε u0 lam Leaf) : Sr2BstPath s t m x e bs Cr' ε u0 lam Leaf' := by
  obtain ⟨vlo, vhi, M, r, hlo, hhi, hM, hr, hMi, hri, hvlo, hvhi, hv⟩ := h
  refine ⟨vlo, vhi, M, r, hlo, hhi, hM, hr, hMi, hri, ?_, ?_, fun v hvI => ?_⟩
  · exact sr2CFM_aff (mul_nonpos_of_nonneg_of_nonpos hh hlo) hvlo h0 h1
  · have := sr2CFM_aff (a := -(sr2CS2_h s t e * vhi)) (q := sr2Dot (sr2CS2_hv t m bs) x +
      r * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)))
      (by nlinarith) (by linarith) h0 h1
    linarith
  · obtain ⟨hu, hN, hl⟩ := hv v hvI
    exact ⟨hu, hN, hL v hu hl⟩

theorem sr2CFM_pathOrd (hh : 0 ≤ sr2CS2_h s t e) (hG : 0 ≤ sr2CS2_G t e) (h0 : 0 ≤ Cr')
    (h1 : Cr' ≤ Cr) (h : Sr2CapPathOrdReal s t m x e bs Cr) :
    Sr2CapPathOrdReal s t m x e bs Cr' := by
  obtain ⟨ε, u0, lam, hε, hp⟩ := h
  exact ⟨ε, u0, lam, hε, sr2CFM_path hh h0 h1 (fun v hu hl => sr2CFM_ordLeaf hG hu h0 h1 hl) hp⟩

theorem sr2CFM_pathBoost (hh : 0 ≤ sr2CS2_h s t e) (hG : 0 ≤ sr2CS2_G t e) (h0 : 0 ≤ Cr')
    (h1 : Cr' ≤ Cr) (h : Sr2CapPathBoostReal s t m x e bs Cr) :
    Sr2CapPathBoostReal s t m x e bs Cr' := by
  obtain ⟨ε, u0, lam, U0, Z, hε, hU0, hZ, hg, hmn⟩ := h
  exact ⟨ε, u0, lam, U0, Z, hε, hU0, hZ,
    sr2CFM_path hh h0 h1 (fun v _ hl => sr2CFM_guideLeaf h0 h1 hl) hg,
    sr2CFM_path hh h0 h1 (fun v hu hl => sr2CFM_mainLeaf hG hu h0 h1 hl) hmn⟩

end Sr2CFMono

end Modular
end APSPResearch
