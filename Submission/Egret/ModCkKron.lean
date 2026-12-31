/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModCkKron of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModCkE
import Submission.Egret.ModCkDig
set_option maxHeartbeats 1800000

/-!
# ModCk: Kronecker evaluation reads off the signs of all coefficients

For a homogeneous `G : ℤ[u0,u1,u2]` of degree `d ≤ 12` with `ℓ¹ G < 2^(W-1)`, evaluating `G` at
`(2^(13W), 2^W, 1)` packs the 169 coefficient fields `13*α0+α1` into one integer; after adding the bias
`biasN W 169` every digit is nonnegative and clean, and one `land` tests all signs at once.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open MvPolynomial Finset

def kpt (W : ℕ) : Fin 3 → ℤ := ![2 ^ (13 * W), 2 ^ W, 1]

noncomputable def alpha (d f : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (f / 13) + Finsupp.single 1 (f % 13) + Finsupp.single 2 (d - f / 13 - f % 13)

/-- field `f` coefficient of a degree-`d` form. -/
noncomputable def gc (d : ℕ) (G : P3) (f : ℕ) : ℤ :=
  if f / 13 + f % 13 ≤ d then G.coeff (alpha d f) else 0

theorem eq_alpha {d : ℕ} (hd : d ≤ 12) {α : Fin 3 →₀ ℕ} (hα : α 0 + α 1 + α 2 = d) :
    α = alpha d (13 * α 0 + α 1) := by
  have h0 : α 0 ≤ 12 := by omega
  have h1 : α 1 ≤ 12 := by omega
  have e0 : (13 * α 0 + α 1) / 13 = α 0 := by omega
  have e1 : (13 * α 0 + α 1) % 13 = α 1 := by omega
  ext i
  fin_cases i <;> simp [alpha, e0, e1] <;> omega

theorem eval_kpt (W d : ℕ) (hd : d ≤ 12) (G : P3) (hG : G.IsHomogeneous d) :
    eval (kpt W) G = ∑ f ∈ range 169, gc d G f * 2 ^ (W * f) := by
  classical
  rw [eval_eq']
  have hdeg : ∀ α ∈ G.support, α 0 + α 1 + α 2 = d := by
    intro α hα
    have := hG (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hprod : ∀ α ∈ G.support, ∏ i, kpt W i ^ α i = (2 : ℤ) ^ (W * (13 * α 0 + α 1)) := by
    intro α _
    simp only [Fin.prod_univ_three, kpt]
    simp
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [Finset.sum_congr rfl (fun α hα => by rw [hprod α hα])]
  have hmaps : ∀ α ∈ G.support, (fun α : Fin 3 →₀ ℕ => 13 * α 0 + α 1) α ∈ range 169 := by
    intro α hα; have := hdeg α hα; simp only [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro f hf
  have key : ∀ α ∈ G.support, 13 * α 0 + α 1 = f → α = alpha d f ∧ f / 13 + f % 13 ≤ d := by
    intro α hα hφ
    have h := hdeg α hα
    subst hφ
    refine ⟨eq_alpha hd h, ?_⟩
    omega
  by_cases hc : f / 13 + f % 13 ≤ d
  · have hφ : 13 * (alpha d f) 0 + (alpha d f) 1 = f := by simp [alpha]; omega
    rw [Finset.sum_eq_single (alpha d f)]
    · simp only [gc, if_pos hc]
      rw [hφ]
    · intro b hb hne
      simp only [mem_filter] at hb
      exact absurd (key b hb.1 hb.2).1 hne
    · intro hn
      by_cases h0 : G.coeff (alpha d f) = 0
      · simp [gc, hc, h0]
      · exfalso; apply hn
        simp only [mem_filter, mem_support_iff]
        exact ⟨h0, hφ⟩
  · have : (G.support.filter fun α : Fin 3 →₀ ℕ => 13 * α 0 + α 1 = f) = ∅ := by
      ext α; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact absurd (key α h1 h2).2 hc
      · intro h; simp at h
    rw [this]; simp [gc, hc]

theorem abs_gc_le (d : ℕ) (G : P3) (f : ℕ) : (gc d G f).natAbs ≤ l1 G := by
  classical
  unfold gc
  split_ifs
  · by_cases h : G.coeff (alpha d f) = 0
    · simp [h]
    · exact Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_support_iff.mpr h)
  · simp

theorem leaf_coeff_nonneg (W d : ℕ) (hW : 1 ≤ W) (hd : d ≤ 12) (G : P3) (hG : G.IsHomogeneous d)
    (hl : l1 G < 2 ^ (W - 1))
    (h : ((eval (kpt W) G + (biasN W 169 : ℤ)).toNat &&& biasN W 169) = biasN W 169) :
    ∀ α, 0 ≤ G.coeff α := by
  classical
  have hlt : ∀ f, |gc d G f| < 2 ^ (W - 1) := by
    intro f
    have := abs_gc_le d G f
    have h2 : (gc d G f).natAbs < 2 ^ (W - 1) := lt_of_le_of_lt this hl
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hy0 : ∀ f, 0 ≤ gc d G f + 2 ^ (W - 1) := by
    intro f; have := hlt f; rw [abs_lt] at this; linarith [this.1]
  let y : ℕ → ℕ := fun f => (gc d G f + 2 ^ (W - 1)).toNat
  have hy : ∀ f, (y f : ℤ) = gc d G f + 2 ^ (W - 1) := fun f => Int.toNat_of_nonneg (hy0 f)
  have hyW : ∀ f, y f < 2 ^ W := by
    intro f
    have := hlt f; rw [abs_lt] at this
    have h3 : (y f : ℤ) < 2 ^ W := by
      rw [hy]
      have : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; linarith [this]
    exact_mod_cast h3
  have hsum : (eval (kpt W) G + (biasN W 169 : ℤ)) = (Sdig W y 169 : ℤ) := by
    rw [eval_kpt W d hd G hG, biasN_eq W 169 hW]
    unfold Sdig
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    rw [hy]; ring
  have hY : (eval (kpt W) G + (biasN W 169 : ℤ)).toNat = Sdig W y 169 := by
    rw [hsum]; exact Int.toNat_natCast _
  rw [hY] at h
  have hd2 := digits_top W 169 hW y hyW _ rfl h
  intro α
  by_cases hα : G.coeff α = 0
  · simp [hα]
  have hsup : α ∈ G.support := mem_support_iff.mpr hα
  have hdeg : α 0 + α 1 + α 2 = d := by
    have := hG (mem_support_iff.mp hsup)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hf : 13 * α 0 + α 1 < 169 := by omega
  have h1 := hd2 _ hf
  have h3 : (2 : ℤ) ^ (W - 1) ≤ y (13 * α 0 + α 1) := by exact_mod_cast h1
  rw [hy] at h3
  have h4 : 0 ≤ gc d G (13 * α 0 + α 1) := by linarith
  have e0 : (13 * α 0 + α 1) / 13 = α 0 := by omega
  have e1 : (13 * α 0 + α 1) % 13 = α 1 := by omega
  have hc : (13 * α 0 + α 1) / 13 + (13 * α 0 + α 1) % 13 ≤ d := by omega
  unfold gc at h4
  rw [if_pos hc, ← eq_alpha hd hdeg] at h4
  exact h4

end Ck
end Modular
end APSPResearch
