/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound5 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound4
set_option maxHeartbeats 1800000

/-!
# the cap checker §5 (second half): the lower polyhedron and the finite corners (ModSr2CapSound5)

Reference: `cap.md` §5 ("Seek coefficients `W_i < 1` …", the vertex list and
the implementation formulas).

* `sr2Poly_simplex` (abstract): a concave `ψ` on the standard 2-simplex that is `≥ 1` at the
  vertices with `gᵢ ≥ 1` and at the edge points with `g·λ = 1` is `≥ 1` on `{g·λ ≥ 1}`.
* `sr2Poly_two_planes` (**the vertex reduction of §5**): for `Φ(x) = Σ (1−Wᵢ) Fᵢ(xᵢ)` (`Fᵢ = srF`,
  concave nondecreasing, `Wᵢ ≤ 1`) and two planes `a·x ≥ 1`, `b·x ≥ 1` with positive
  coefficients, `Φ ≥ 1` on the polyhedron as soon as it holds on the axis points of the
  polyhedron and at the points of a coordinate face where both planes are tight.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Poly

/-- The standard 2-simplex. -/
def sr2PolyD : Set (Fin 3 → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}

/-- The vertex `e_i`. -/
def sr2PolyE (i : Fin 3) : Fin 3 → ℝ := fun m => if m = i then 1 else 0

private theorem sr2Poly_sum_E (g : Fin 3 → ℝ) (i : Fin 3) :
    ∑ m, g m * sr2PolyE i m = g i := by
  simp [sr2PolyE]

private theorem sr2Poly_E_nonneg (i m : Fin 3) : 0 ≤ sr2PolyE i m := by
  unfold sr2PolyE; split_ifs <;> norm_num

private theorem sr2Poly_comb_mem (a b : Fin 3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (fun m => θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) ∈ sr2PolyD := by
  refine ⟨fun m => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg h0 (sr2Poly_E_nonneg _ _))
      (mul_nonneg (by linarith) (sr2Poly_E_nonneg _ _))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [sr2PolyE]

private theorem sr2Poly_E_mem (i : Fin 3) : sr2PolyE i ∈ sr2PolyD := by
  refine ⟨fun m => ?_, ?_⟩
  · unfold sr2PolyE; split_ifs <;> norm_num
  · simp [sr2PolyE]

/-- Concavity on the simplex, two points. -/
private theorem sr2Poly_conc2 {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ)
    {x y : Fin 3 → ℝ} (hx : x ∈ sr2PolyD) (hy : y ∈ sr2PolyD) (hx1 : 1 ≤ ψ x) (hy1 : 1 ≤ ψ y)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 ≤ ψ (fun m => θ * x m + (1 - θ) * y m) := by
  have h := hψ.2 hx hy hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ) (by ring)
  have e : θ • x + (1 - θ) • y = fun m => θ * x m + (1 - θ) * y m := by
    funext m; simp [smul_eq_mul]
  rw [e] at h
  simp only [smul_eq_mul] at h
  nlinarith

/-- Edge case: points of the edge `[e_i, e_j]`. -/
private theorem sr2Poly_edge {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ) (g : Fin 3 → ℝ)
    (hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i))
    (hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : 1 ≤ p * g i + (1 - p) * g j) :
    1 ≤ ψ (fun m => p * sr2PolyE i m + (1 - p) * sr2PolyE j m) := by
  -- the crossing point `θ e_a + (1−θ) e_b` with `θ g_a + (1−θ) g_b = 1`
  have cross : ∀ a b : Fin 3, a ≠ b → a ≠ k → b ≠ k → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      θ * g a + (1 - θ) * g b = 1 →
      1 ≤ ψ (fun m => θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) := by
    intro a b hab hak hbk θ h0 h1 hg1
    apply hC _ (sr2Poly_comb_mem a b h0 h1)
    · exact ⟨k, by simp [sr2PolyE, Ne.symm hak, Ne.symm hbk]⟩
    · have : ∑ m, g m * (θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) =
          θ * (∑ m, g m * sr2PolyE a m) + (1 - θ) * ∑ m, g m * sr2PolyE b m := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [this, sr2Poly_sum_E, sr2Poly_sum_E]; exact hg1
  -- general reduction: `p e_a + (1−p) e_b` with `g_b < 1 ≤ ...`
  have half : ∀ a b : Fin 3, a ≠ b → a ≠ k → b ≠ k → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      1 ≤ p * g a + (1 - p) * g b → g b < 1 →
      1 ≤ ψ (fun m => p * sr2PolyE a m + (1 - p) * sr2PolyE b m) := by
    intro a b hab hak hbk p h0 h1 hg hb
    have hga : 1 ≤ g a := by
      by_contra hc; push Not at hc
      rcases eq_or_lt_of_le h0 with hp | hp
      · rw [← hp] at hg; linarith
      · nlinarith [mul_pos hp (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb.le)]
    set θ := (1 - g b) / (g a - g b)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hθg : θ * g a + (1 - θ) * g b = 1 := by
      have : θ * (g a - g b) = 1 - g b := div_mul_cancel₀ _ (by linarith)
      linarith
    have hpθ : θ ≤ p := by
      simp only [θ]; rw [div_le_iff₀ (by linarith)]; nlinarith
    have hw := cross a b hab hak hbk θ hθ0.le hθ1 hθg
    rcases eq_or_lt_of_le hθ1 with heq | hlt
    · have hp : p = 1 := by linarith
      have : (fun m => p * sr2PolyE a m + (1 - p) * sr2PolyE b m) =
          (fun m => θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m) := by rw [hp, heq]
      rw [this]; exact hw
    · set α := (p - θ) / (1 - θ)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hva := hV a hga
      have hmemw := sr2Poly_comb_mem a b hθ0.le hθ1
      have h := sr2Poly_conc2 hψ (sr2Poly_E_mem a) hmemw hva hw hα0 hα1
      have e : (fun m => α * sr2PolyE a m + (1 - α) * (θ * sr2PolyE a m + (1 - θ) * sr2PolyE b m))
          = (fun m => p * sr2PolyE a m + (1 - p) * sr2PolyE b m) := by
        funext m
        have h1θ : (1 - θ) ≠ 0 := by linarith
        simp only [α]; field_simp; ring
      rw [e] at h; exact h
  by_cases hgi : 1 ≤ g i
  · by_cases hgj : 1 ≤ g j
    · have h := sr2Poly_conc2 hψ (sr2Poly_E_mem i) (sr2Poly_E_mem j) (hV i hgi) (hV j hgj) hp0 hp1
      exact h
    · push Not at hgj; exact half i j hij hik hjk p hp0 hp1 hg hgj
  · push Not at hgi
    have h := half j i (Ne.symm hij) hjk hik (1 - p) (by linarith) (by linarith)
      (by linarith) hgi
    have e : (fun m => (1 - p) * sr2PolyE j m + (1 - (1 - p)) * sr2PolyE i m) =
        (fun m => p * sr2PolyE i m + (1 - p) * sr2PolyE j m) := by funext m; ring
    rw [e] at h; exact h

/-- Edge case in coordinates: a simplex point with a zero coordinate. -/
private theorem sr2Poly_edge' {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ) (g : Fin 3 → ℝ)
    (hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i))
    (hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l)
    (l : Fin 3 → ℝ) (hl : l ∈ sr2PolyD) (hz : ∃ k, l k = 0) (hg : 1 ≤ ∑ m, g m * l m) :
    1 ≤ ψ l := by
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨k, hk⟩ := hz
  simp only [Fin.sum_univ_three] at hl1 hg
  have key : ∀ i j : Fin 3, i ≠ j → i ≠ k → j ≠ k → l i + l j = 1 →
      1 ≤ l i * g i + (1 - l i) * g j →
      l = (fun m => l i * sr2PolyE i m + (1 - l i) * sr2PolyE j m) →
      1 ≤ ψ l := by
    intro i j hij hik hjk _ hg' hl'
    rw [hl']
    exact sr2Poly_edge hψ g hV hC i j k hij hik hjk (l i) (hl0 i) (by linarith [hl0 j]) hg'
  fin_cases k
  · refine key 1 2 (by decide) (by decide) (by decide) (by simp at hk; linarith) ?_ ?_
    · simp at hk ⊢; rw [hk] at hg
      have e : 1 - l 1 = l 2 := by linarith
      rw [e]; linarith
    · funext m; fin_cases m <;> simp [sr2PolyE] at hk ⊢ <;> linarith
  · refine key 0 2 (by decide) (by decide) (by decide) (by simp at hk; linarith) ?_ ?_
    · simp at hk ⊢; rw [hk] at hg
      have e : 1 - l 0 = l 2 := by linarith
      rw [e]; linarith
    · funext m; fin_cases m <;> simp [sr2PolyE] at hk ⊢ <;> linarith
  · refine key 0 1 (by decide) (by decide) (by decide) (by simp at hk; linarith) ?_ ?_
    · simp at hk ⊢; rw [hk] at hg
      have e : 1 - l 0 = l 1 := by linarith
      rw [e]; linarith
    · funext m; fin_cases m <;> simp [sr2PolyE] at hk ⊢ <;> linarith

/-- **Abstract vertex reduction on the simplex.** -/
theorem sr2Poly_simplex {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ConcaveOn ℝ sr2PolyD ψ) (g : Fin 3 → ℝ)
    (hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i))
    (hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l)
    (l : Fin 3 → ℝ) (hl : l ∈ sr2PolyD) (hg : 1 ≤ ∑ m, g m * l m) : 1 ≤ ψ l := by
  by_cases hz : ∃ k, l k = 0
  · exact sr2Poly_edge' hψ g hV hC l hl hz hg
  push Not at hz
  have hpos : ∀ m, 0 < l m := fun m => lt_of_le_of_ne (hl.1 m) (Ne.symm (hz m))
  set d : Fin 3 → ℝ := ![g 1 - g 2, g 2 - g 0, g 0 - g 1] with hd
  have hdsum : ∑ m, d m = 0 := by simp [d, Fin.sum_univ_three]
  have hdg : ∑ m, g m * d m = 0 := by simp [d, Fin.sum_univ_three]; ring
  by_cases hd0 : ∀ m, d m = 0
  · -- all `g` equal: every vertex is good
    have h01 : g 0 = g 1 := by have := hd0 2; simp [d] at this; linarith
    have h12 : g 1 = g 2 := by have := hd0 0; simp [d] at this; linarith
    have hl1 := hl.2; simp only [Fin.sum_univ_three] at hl1 hg
    have hc : 1 ≤ g 0 := by
      rw [← h12, ← h01] at hg
      have : g 0 * l 0 + g 0 * l 1 + g 0 * l 2 = g 0 := by
        rw [← mul_add, ← mul_add, hl1, mul_one]
      linarith
    -- `l = l0 e0 + (1-l0) m` with `m` on the opposite edge
    have hp1 : l 0 < 1 := by have := hpos 1; have := hpos 2; linarith
    have hne : 1 - l 0 ≠ 0 := by linarith
    set mm : Fin 3 → ℝ := ![0, l 1 / (1 - l 0), l 2 / (1 - l 0)]
    have hmsum : l 1 / (1 - l 0) + l 2 / (1 - l 0) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; linarith
    have hmm : mm ∈ sr2PolyD := by
      refine ⟨fun m => ?_, ?_⟩
      · fin_cases m <;> simp [mm] <;> exact div_nonneg (hl.1 _) (by linarith)
      · simp only [Fin.sum_univ_three, mm]; simp; exact hmsum
    have hmm1 : 1 ≤ ψ mm := by
      apply sr2Poly_edge' hψ g hV hC mm hmm ⟨0, by simp [mm]⟩
      simp only [Fin.sum_univ_three, mm]; simp
      rw [← h12, ← h01]
      have : g 0 * (l 1 / (1 - l 0)) + g 0 * (l 2 / (1 - l 0)) = g 0 := by
        rw [← mul_add, hmsum, mul_one]
      linarith
    have h := sr2Poly_conc2 hψ (sr2Poly_E_mem 0) hmm (hV 0 hc) hmm1 (hl.1 0) hp1.le
    have e : (fun m => l 0 * sr2PolyE 0 m + (1 - l 0) * mm m) = l := by
      funext m
      fin_cases m
      · simp [mm, sr2PolyE]
      · simp [mm, sr2PolyE]; field_simp
      · simp [mm, sr2PolyE]; field_simp
    rw [e] at h; exact h
  push Not at hd0
  obtain ⟨m0, hm0⟩ := hd0
  -- `d` has a negative and a positive coordinate
  have hneg : ∃ m, d m < 0 := by
    by_contra h; push Not at h
    rcases lt_or_gt_of_ne hm0 with h1 | h1
    · linarith [h m0]
    · have : 0 < ∑ m, d m := Finset.sum_pos' (fun m _ => h m) ⟨m0, Finset.mem_univ _, h1⟩
      linarith
  have hposd : ∃ m, 0 < d m := by
    by_contra h; push Not at h
    rcases lt_or_gt_of_ne hm0 with h1 | h1
    · have : ∑ m, d m < 0 := Finset.sum_neg' (fun m _ => h m) ⟨m0, Finset.mem_univ _, h1⟩
      linarith
    · linarith [h m0]
  -- the two exit times
  set Sn := Finset.univ.filter (fun m => d m < 0)
  set Sp := Finset.univ.filter (fun m => 0 < d m)
  have hSn : Sn.Nonempty := by
    obtain ⟨m, hm⟩ := hneg; exact ⟨m, by simp [Sn, hm]⟩
  have hSp : Sp.Nonempty := by
    obtain ⟨m, hm⟩ := hposd; exact ⟨m, by simp [Sp, hm]⟩
  obtain ⟨mτ, hmτ, hτeq⟩ := Finset.exists_mem_eq_inf' hSn (fun m => l m / (-d m))
  obtain ⟨mσ, hmσ, hσeq⟩ := Finset.exists_mem_eq_inf' hSp (fun m => l m / d m)
  set τ := Sn.inf' hSn (fun m => l m / (-d m))
  set σ := Sp.inf' hSp (fun m => l m / d m)
  have hmτ' : d mτ < 0 := by simpa [Sn] using hmτ
  have hmσ' : 0 < d mσ := by simpa [Sp] using hmσ
  have hτpos : 0 < τ := by
    rw [hτeq]; exact div_pos (hpos _) (by linarith)
  have hσpos : 0 < σ := by
    rw [hσeq]; exact div_pos (hpos _) hmσ'
  set up : Fin 3 → ℝ := fun m => l m + τ * d m
  set um : Fin 3 → ℝ := fun m => l m - σ * d m
  have hup : up ∈ sr2PolyD := by
    refine ⟨fun m => ?_, ?_⟩
    · show 0 ≤ l m + τ * d m
      rcases le_or_gt 0 (d m) with h | h
      · nlinarith [hpos m]
      · have hle : τ ≤ l m / (-d m) := Finset.inf'_le _ (by simp [Sn, h])
        rw [le_div_iff₀ (by linarith)] at hle; linarith
    · simp only [up, Finset.sum_add_distrib, ← Finset.mul_sum, hdsum, hl.2]; ring
  have hum : um ∈ sr2PolyD := by
    refine ⟨fun m => ?_, ?_⟩
    · show 0 ≤ l m - σ * d m
      rcases le_or_gt (d m) 0 with h | h
      · nlinarith [hpos m]
      · have hle : σ ≤ l m / d m := Finset.inf'_le _ (by simp [Sp, h])
        rw [le_div_iff₀ h] at hle; linarith
    · simp only [um, Finset.sum_sub_distrib, ← Finset.mul_sum, hdsum, hl.2]; ring
  have hgup : ∑ m, g m * up m = ∑ m, g m * l m := by
    simp only [up, mul_add, Finset.sum_add_distrib]
    have : ∑ m, g m * (τ * d m) = τ * ∑ m, g m * d m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, hdg]; ring
  have hgum : ∑ m, g m * um m = ∑ m, g m * l m := by
    simp only [um, mul_sub, Finset.sum_sub_distrib]
    have : ∑ m, g m * (σ * d m) = σ * ∑ m, g m * d m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, hdg]; ring
  have hup0 : up mτ = 0 := by
    show l mτ + τ * d mτ = 0
    rw [hτeq, div_neg, neg_mul, div_mul_cancel₀ _ hmτ'.ne]; ring
  have hum0 : um mσ = 0 := by
    show l mσ - σ * d mσ = 0
    rw [hσeq, div_mul_cancel₀ _ hmσ'.ne']; ring
  have h1 := sr2Poly_edge' hψ g hV hC up hup ⟨mτ, hup0⟩ (hgup ▸ hg)
  have h2 := sr2Poly_edge' hψ g hV hC um hum ⟨mσ, hum0⟩ (hgum ▸ hg)
  set θ := σ / (σ + τ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h := sr2Poly_conc2 hψ hup hum h1 h2 hθ0 hθ1
  have e : (fun m => θ * up m + (1 - θ) * um m) = l := by
    funext m
    simp only [θ, up, um]
    field_simp
    ring
  rw [e] at h; exact h

/-- The weighted objective `Φ(x) = Σ (1 − Wᵢ) Fᵢ(xᵢ)` of (7). -/
noncomputable def sr2Phi (s t W : Fin 3 → ℝ) (e : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (1 - W i) * srF (s i) e (t i) (x i)

theorem sr2Phi_mono (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (ht : ∀ i, 0 < t i)
    (hW : ∀ i, W i ≤ 1) {x y : Fin 3 → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) :
    sr2Phi s t W e y ≤ sr2Phi s t W e x := by
  unfold sr2Phi
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (srF_monoOn he (ht i) (hy0 i) ((hy0 i).trans (hyx i)) (hyx i)) (by linarith [hW i])

private theorem sr2PolyD_convex : Convex ℝ sr2PolyD := by
  intro x hx y hy α β hα hβ hαβ
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    linarith

private theorem sr2Poly_psi_concave (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e)
    (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1) (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ConcaveOn ℝ sr2PolyD (fun l => sr2Phi s t W e (fun i => l i / a i)) := by
  refine ⟨sr2PolyD_convex, fun x hx y hy α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul, sr2Phi, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hc := (srF_concaveOn (s := s i) he (ht i)).2
    (show x i / a i ∈ Set.Ici (0 : ℝ) from div_nonneg (hx.1 i) (ha i).le)
    (show y i / a i ∈ Set.Ici (0 : ℝ) from div_nonneg (hy.1 i) (ha i).le) hα hβ hαβ
  simp only [smul_eq_mul] at hc
  have e1 : (α • x + β • y) i / a i = α * (x i / a i) + β * (y i / a i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1]
  have h1W : 0 ≤ 1 - W i := by linarith [hW i]
  nlinarith [mul_le_mul_of_nonneg_left hc h1W]

private theorem sr2Poly_core (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1) (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hax : ∀ i (r : ℝ), 0 ≤ r → 1 ≤ a i * r → 1 ≤ b i * r → 1 ≤ (1 - W i) * srF (s i) e (t i) r)
    (hface : ∀ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) → (∃ k, y k = 0) → ∑ i, a i * y i = 1 →
      ∑ i, b i * y i = 1 → 1 ≤ sr2Phi s t W e y)
    (y : Fin 3 → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hya : ∑ i, a i * y i = 1) (hyb : 1 ≤ ∑ i, b i * y i) :
    1 ≤ sr2Phi s t W e y := by
  set ψ : (Fin 3 → ℝ) → ℝ := fun l => sr2Phi s t W e (fun i => l i / a i)
  have hψ := sr2Poly_psi_concave s t W e he ht hW a ha
  set g : Fin 3 → ℝ := fun i => b i / a i
  have hF0 : ∀ i, srF (s i) e (t i) 0 = 0 := fun i => by
    unfold srF; rw [min_eq_left (hs i)]; ring
  have hV : ∀ i, 1 ≤ g i → 1 ≤ ψ (sr2PolyE i) := by
    intro i hgi
    have hpt : (fun m => sr2PolyE i m / a m) = fun m => if m = i then 1 / a i else 0 := by
      funext m; unfold sr2PolyE; split_ifs with h <;> simp [h]
    show 1 ≤ sr2Phi s t W e (fun m => sr2PolyE i m / a m)
    rw [hpt]
    have hsum : sr2Phi s t W e (fun m => if m = i then 1 / a i else 0) =
        (1 - W i) * srF (s i) e (t i) (1 / a i) := by
      unfold sr2Phi
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [hm, hF0]
      · simp
    rw [hsum]
    apply hax i (1 / a i) (by have := ha i; positivity)
    · rw [mul_one_div_cancel (ha i).ne']
    · have : b i * (1 / a i) = g i := by simp [g]; ring
      linarith
  have hC : ∀ l ∈ sr2PolyD, (∃ k, l k = 0) → ∑ m, g m * l m = 1 → 1 ≤ ψ l := by
    intro l hl hz hgl
    apply hface (fun i => l i / a i) (fun i => div_nonneg (hl.1 i) (ha i).le)
    · obtain ⟨k, hk⟩ := hz; exact ⟨k, by simp [hk]⟩
    · rw [← hl.2]; exact Finset.sum_congr rfl fun i _ => by field_simp [(ha i).ne']
    · rw [← hgl]; exact Finset.sum_congr rfl fun i _ => by simp only [g]; field_simp [(ha i).ne']
  have hl : (fun i => a i * y i) ∈ sr2PolyD :=
    ⟨fun i => mul_nonneg (ha i).le (hy0 i), hya⟩
  have hgl : 1 ≤ ∑ m, g m * (a m * y m) := by
    rw [show ∑ m, g m * (a m * y m) = ∑ m, b m * y m from
      Finset.sum_congr rfl fun m _ => by simp only [g]; field_simp [(ha m).ne']]
    exact hyb
  have h := sr2Poly_simplex hψ g hV hC _ hl hgl
  have e : (fun i => a i * y i / a i) = y := by funext i; field_simp [(ha i).ne']
  simpa [ψ, e] using h

/-- **Vertex reduction for two planes** (`cap.md` §5): on `{x ≥ 0, a·x ≥ 1, b·x ≥ 1}` with
positive coefficients, `Φ ≥ 1` follows from the axis points and the tight face points. -/
theorem sr2Poly_two_planes (s t W : Fin 3 → ℝ) (e : ℝ) (he : 0 < e) (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1) (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i)
    (hax : ∀ i (r : ℝ), 0 ≤ r → 1 ≤ a i * r → 1 ≤ b i * r → 1 ≤ (1 - W i) * srF (s i) e (t i) r)
    (hface : ∀ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) → (∃ k, y k = 0) → ∑ i, a i * y i = 1 →
      ∑ i, b i * y i = 1 → 1 ≤ sr2Phi s t W e y)
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxa : 1 ≤ ∑ i, a i * x i) (hxb : 1 ≤ ∑ i, b i * x i) :
    1 ≤ sr2Phi s t W e x := by
  set μ := min (∑ i, a i * x i) (∑ i, b i * x i)
  have hμ1 : 1 ≤ μ := le_min hxa hxb
  have hμ0 : 0 < μ := by linarith
  set y : Fin 3 → ℝ := fun i => x i / μ
  have hy0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx0 i) hμ0.le
  have hyx : ∀ i, y i ≤ x i := fun i => div_le_self (hx0 i) hμ1
  have hya : ∑ i, a i * y i = (∑ i, a i * x i) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
  have hyb : ∑ i, b i * y i = (∑ i, b i * x i) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
  refine le_trans ?_ (sr2Phi_mono s t W e he ht hW hy0 hyx)
  rcases le_total (∑ i, a i * x i) (∑ i, b i * x i) with h | h
  · have hμ : μ = ∑ i, a i * x i := min_eq_left h
    apply sr2Poly_core s t W e he hs ht hW a b ha hax hface y hy0
    · rw [hya, hμ, div_self (by linarith)]
    · rw [hyb, le_div_iff₀ hμ0, one_mul, hμ]; exact h
  · have hμ : μ = ∑ i, b i * x i := min_eq_right h
    apply sr2Poly_core s t W e he hs ht hW b a hb (fun i r h0 h1 h2 => hax i r h0 h2 h1)
      (fun y h0 hk h1 h2 => hface y h0 hk h2 h1) y hy0
    · rw [hyb, hμ, div_self (by linarith)]
    · rw [hya, le_div_iff₀ hμ0, one_mul, hμ]; exact h

end Sr2Poly

section Sr2Corner

theorem sr2Fin3_cases {a b : Fin 3} (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (k : Fin 3) :
    k = a ∨ k = b ∨ k = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all

theorem sr2Fin3_sum {a b : Fin 3} (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (f : Fin 3 → ℝ) :
    ∑ i, f i = f a + f b + f 1 := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp_all <;> ring

/-- `srF` dominates the unclipped quadratic. -/
theorem sr2F_ge_poly (s e t x : ℝ) (het : 0 < e * t) :
    x * (2 * s - x) / (e * t) ≤ srF s e t x := by
  unfold srF
  apply div_le_div_of_nonneg_right _ het.le
  rcases le_total x s with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; nlinarith [sq_nonneg (x - s)]

theorem sr2F_zero (s e t : ℝ) (hs : 0 ≤ s) : srF s e t 0 = 0 := by
  unfold srF; rw [min_eq_left hs]; ring

/-- `F(e) = 1` when `t = 2s − e` and `e ≤ s`. -/
theorem sr2F_e (s e t : ℝ) (he : 0 < e) (ht : t = 2 * s - e) (hes : e ≤ s) :
    srF s e t e = 1 := by
  rw [srF_eq_of_le hes, ht, div_self]; have : 0 < 2 * s - e := by linarith
  positivity

/-- **Axis coefficient** (`cap.md` §5, implementation): `W ≤ v/(1+v)` with
`v = z(t − e − z)/(e t)` gives `(1 − W) F(e + z) ≥ 1`. -/
theorem sr2Corner_axis (s e t z W : ℝ) (he : 0 < e) (ht : t = 2 * s - e) (hte : 0 < t)
    (hz : 0 ≤ z) (hv : 0 ≤ z * (t - e - z) / (e * t))
    (hW : W ≤ (z * (t - e - z) / (e * t)) / (1 + z * (t - e - z) / (e * t))) :
    1 ≤ (1 - W) * srF s e t (e + z) := by
  set v := z * (t - e - z) / (e * t)
  have het : 0 < e * t := mul_pos he hte
  have hF : 1 + v ≤ srF s e t (e + z) := by
    refine le_trans (le_of_eq ?_) (sr2F_ge_poly s e t (e + z) het)
    have hnum : (e + z) * (2 * s - (e + z)) = e * t + z * (t - e - z) := by rw [ht]; ring
    rw [hnum, add_div, div_self het.ne']
  have h1W : 1 ≤ (1 - W) * (1 + v) := by
    have : v / (1 + v) * (1 + v) = v := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hW1 : W ≤ 1 := by
    have : v / (1 + v) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hF (by linarith : (0:ℝ) ≤ 1 - W)]

/-- **Mixed coefficient** (`cap.md` §5): at `x_i = x, x_j = e − x`. -/
theorem sr2Corner_mixed (si sj e ti tj x Wi Wj : ℝ) (he : 0 < e) (hti : ti = 2 * si - e)
    (htj : tj = 2 * sj - e) (hti0 : 0 < ti) (htj0 : 0 < tj) (hx0 : 0 < x) (hxe : x < e)
    (hWi : Wi ≤ 1) (hWj1 : Wj ≤ 1)
    (hWj : Wj ≤ (x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) / (1 + x / tj)) :
    1 ≤ (1 - Wi) * srF si e ti x + (1 - Wj) * srF sj e tj (e - x) := by
  have hi := sr2F_ge_poly si e ti x (mul_pos he hti0)
  have hj := sr2F_ge_poly sj e tj (e - x) (mul_pos he htj0)
  have hden : 0 < 1 + x / tj := by positivity
  rw [le_div_iff₀ hden] at hWj
  have hex : 0 < e - x := by linarith
  -- exact identity for the unclipped values
  have key : 1 ≤ (1 - Wi) * (x * (2 * si - x) / (e * ti)) +
      (1 - Wj) * ((e - x) * (2 * sj - (e - x)) / (e * tj)) := by
    have e1 : 2 * si = ti + e := by linarith
    have e2 : 2 * sj = tj + e := by linarith
    rw [e1, e2]
    have h' : Wj * (1 + x / tj) * (e - x) ≤
        (x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) * (e - x) :=
      mul_le_mul_of_nonneg_right hWj hex.le
    have expand : (1 - Wi) * (x * (ti + e - x) / (e * ti)) +
        (1 - Wj) * ((e - x) * (tj + e - (e - x)) / (e * tj)) - 1 =
        ((x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) * (e - x) -
          Wj * (1 + x / tj) * (e - x)) / e := by
      field_simp; ring
    have : 0 ≤ ((x * (1 / ti + 1 / tj) - Wi * x * (1 / (e - x) + 1 / ti)) * (e - x) -
          Wj * (1 + x / tj) * (e - x)) / e := div_nonneg (by linarith) he.le
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hi (by linarith : (0:ℝ) ≤ 1 - Wi),
    mul_le_mul_of_nonneg_left hj (by linarith : (0:ℝ) ≤ 1 - Wj)]

set_option maxHeartbeats 3200000 in
/-- **The basic corner test** (`cap.md` §5, the two planes `Y ≥ 0`, `Y ≥ C(H − D q)` with the
long axes `a, b` (`{a, b} = {0, 2}`) and `H = x_a − x_b − X`, `q = 1 − x₁`): the listed vertex
tests imply (7) for every contact. Here `T = X + D`, `B₀ = T − D e`. -/
theorem sr2Corner_basic (s t W : Fin 3 → ℝ) (e X C D : ℝ) {a b : Fin 3}
    (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (he : 0 < e) (hs : ∀ i, e < s i) (ht : ∀ i, t i = 2 * s i - e) (hW : ∀ i, W i ≤ 1)
    (hC0 : 0 < C) (hC1 : C < 1) (hD0 : -1 < D) (hD1 : D < 1)
    (hT0 : -e < X + D) (hT1 : X + D < e)
    (haxA : 1 ≤ (1 - W a) * srF (s a) e (t a) (e + C * (e - (X + D)) / (1 - C)))
    (haxB : W b ≤ 0)
    (hax1p : 0 < X + D - D * e → W 1 ≤ 0)
    (hax1n : X + D - D * e ≤ 0 →
      1 ≤ (1 - W 1) * srF (s 1) e (t 1) (e + C * (D * e - (X + D)) / (1 - C * D)))
    (hmix : 1 ≤ (1 - W a) * srF (s a) e (t a) ((e + (X + D)) / 2) +
      (1 - W b) * srF (s b) e (t b) ((e - (X + D)) / 2))
    (hmixA : 0 < X + D - D * e →
      1 ≤ (1 - W a) * srF (s a) e (t a) ((X + D - D * e) / (1 - D)) +
        (1 - W 1) * srF (s 1) e (t 1) (e - (X + D - D * e) / (1 - D)))
    (hmixB : X + D - D * e ≤ 0 →
      1 ≤ (1 - W b) * srF (s b) e (t b) ((D * e - (X + D)) / (1 + D)) +
        (1 - W 1) * srF (s 1) e (t 1) (e - (D * e - (X + D)) / (1 + D)))
    (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hY : e ≤ x 0 + x 1 + x 2)
    (hpl : C * (x a - x b - X - D * (1 - x 1)) ≤ x 0 + x 1 + x 2 - e) :
    1 ≤ sr2Phi s t W e x := by
  set T := X + D with hTdef
  set κ := e - C * T with hκ
  have hκ0 : 0 < κ := by
    rcases le_total 0 T with h | h
    · nlinarith
    · nlinarith
  have hs0 : ∀ i, 0 ≤ s i := fun i => (he.trans (hs i)).le
  have ht0 : ∀ i, 0 < t i := fun i => by rw [ht i]; linarith [hs i]
  have hsum := sr2Fin3_sum hab ha1 hb1
  have hF0 : ∀ i, srF (s i) e (t i) 0 = 0 := fun i => sr2F_zero _ _ _ (hs0 i)
  have hFe : ∀ i, srF (s i) e (t i) e = 1 := fun i => sr2F_e _ _ _ he (ht i) (hs i).le
  have hmono : ∀ i (u v : ℝ), 0 ≤ u → u ≤ v → srF (s i) e (t i) u ≤ srF (s i) e (t i) v :=
    fun i u v hu huv => srF_monoOn he (ht0 i) hu (hu.trans huv) huv
  set A : Fin 3 → ℝ := fun _ => 1 / e
  set Bv : Fin 3 → ℝ := fun i =>
    (if i = a then 1 - C else if i = b then 1 + C else 1 - C * D) / κ
  have hBa : Bv a = (1 - C) / κ := by simp [Bv]
  have hBb : Bv b = (1 + C) / κ := by simp [Bv, Ne.symm hab]
  have hB1 : Bv 1 = (1 - C * D) / κ := by simp [Bv, Ne.symm ha1, Ne.symm hb1]
  have hA_sum : ∀ y : Fin 3 → ℝ, ∑ i, A i * y i = (y a + y b + y 1) / e := fun y => by
    rw [hsum (fun i => A i * y i)]; simp only [A]; ring
  have hB_sum : ∀ y : Fin 3 → ℝ, ∑ i, Bv i * y i =
      ((1 - C) * y a + (1 + C) * y b + (1 - C * D) * y 1) / κ := fun y => by
    rw [hsum (fun i => Bv i * y i), hBa, hBb, hB1]; ring
  have hy012 : ∀ y : Fin 3 → ℝ, y 0 + y 1 + y 2 = y a + y b + y 1 := fun y => by
    have := hsum y; rw [Fin.sum_univ_three] at this; linarith
  have hCD : 0 < 1 - C * D := by nlinarith
  have hPhi : ∀ y : Fin 3 → ℝ, sr2Phi s t W e y =
      (1 - W a) * srF (s a) e (t a) (y a) + (1 - W b) * srF (s b) e (t b) (y b) +
        (1 - W 1) * srF (s 1) e (t 1) (y 1) := fun y => by
    unfold sr2Phi; rw [hsum (fun i => (1 - W i) * srF (s i) e (t i) (y i))]
  have hFnn : ∀ i (u : ℝ), 0 ≤ u → 0 ≤ (1 - W i) * srF (s i) e (t i) u := fun i u hu =>
    mul_nonneg (by linarith [hW i]) (by rw [← hF0 i]; exact hmono i 0 u le_rfl hu)
  apply sr2Poly_two_planes s t W e he hs0 ht0 hW A Bv (fun _ => by positivity)
    (fun i => by
      rcases sr2Fin3_cases hab ha1 hb1 i with h | h | h <;> subst h
      · rw [hBa]; exact div_pos (by linarith) hκ0
      · rw [hBb]; exact div_pos (by linarith) hκ0
      · rw [hB1]; exact div_pos hCD hκ0)
  · -- axis points
    intro i r hr hra hrb
    have hre : e ≤ r := by simp only [A] at hra; rwa [one_div_mul_eq_div, one_le_div he] at hra
    rcases sr2Fin3_cases hab ha1 hb1 i with h | h | h <;> subst h
    · rw [hBa, div_mul_eq_mul_div, one_le_div hκ0] at hrb
      have hr' : e + C * (e - T) / (1 - C) ≤ r := by
        have : e + C * (e - T) / (1 - C) = κ / (1 - C) := by
          have h1C : (1 - C) ≠ 0 := by linarith
          rw [hκ]; field_simp; ring
        rw [this, div_le_iff₀ (by linarith)]; linarith
      have hz : 0 ≤ e + C * (e - T) / (1 - C) := by
        have : 0 ≤ C * (e - T) / (1 - C) := div_nonneg (by nlinarith) (by linarith)
        linarith
      exact haxA.trans (mul_le_mul_of_nonneg_left (hmono _ _ _ hz hr') (by linarith [hW i]))
    · have h1 := hmono i e r he.le hre
      rw [hFe] at h1
      nlinarith [hW i]
    · by_cases hB0 : 0 < T - D * e
      · have h1 := hmono 1 e r he.le hre
        rw [hFe] at h1
        nlinarith [hax1p hB0, hW 1]
      · push Not at hB0
        rw [hB1, div_mul_eq_mul_div, one_le_div hκ0] at hrb
        have hr' : e + C * (D * e - T) / (1 - C * D) ≤ r := by
          have : e + C * (D * e - T) / (1 - C * D) = κ / (1 - C * D) := by
            have h1C : (1 - C * D) ≠ 0 := hCD.ne'
            rw [hκ]; field_simp; ring
          rw [this, div_le_iff₀ hCD]; linarith
        have hz : 0 ≤ e + C * (D * e - T) / (1 - C * D) := by
          have : 0 ≤ C * (D * e - T) / (1 - C * D) := div_nonneg (by nlinarith) hCD.le
          linarith
        exact (hax1n hB0).trans
          (mul_le_mul_of_nonneg_left (hmono _ _ _ hz hr') (by linarith [hW 1]))
  · -- face points
    intro y hy0 hk hya hyb
    rw [hA_sum, div_eq_one_iff_eq he.ne'] at hya
    rw [hB_sum, div_eq_one_iff_eq hκ0.ne'] at hyb
    rw [hPhi]
    obtain ⟨k, hk⟩ := hk
    rcases sr2Fin3_cases hab ha1 hb1 k with h | h | h <;> subst h
    · -- `y_a = 0`
      rw [hk] at hya hyb ⊢
      rw [hF0, mul_zero, zero_add]
      have hyb' : y b = (D * e - T) / (1 + D) := by
        rw [eq_div_iff (by linarith)]
        have : C * (y b * (1 + D)) = C * (D * e - T) := by nlinarith
        exact mul_left_cancel₀ hC0.ne' this
      by_cases hB0 : 0 < T - D * e
      · exfalso
        have : (D * e - T) / (1 + D) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith [hy0 b]
      · push Not at hB0
        have hy1 : y 1 = e - (D * e - T) / (1 + D) := by linarith
        rw [hyb', hy1]; exact hmixB hB0
    · -- `y_b = 0`
      rw [hk] at hya hyb ⊢
      rw [hF0 k, mul_zero, add_zero]
      have hya' : y a = (T - D * e) / (1 - D) := by
        rw [eq_div_iff (by linarith)]
        have : C * (y a * (1 - D)) = C * (T - D * e) := by nlinarith
        exact mul_left_cancel₀ hC0.ne' this
      by_cases hB0 : 0 < T - D * e
      · have hy1 : y 1 = e - (T - D * e) / (1 - D) := by linarith
        rw [hya', hy1]; exact hmixA hB0
      · push Not at hB0
        have hya0 : y a = 0 := by
          have : (T - D * e) / (1 - D) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 (by linarith)
          linarith [hy0 a]
        have hB00 : T - D * e = 0 := by
          rw [hya0, eq_comm, div_eq_zero_iff] at hya'
          rcases hya' with h | h
          · exact h
          · exfalso; linarith
        have hy1 : y 1 = e := by linarith
        rw [hya0, hF0, mul_zero, zero_add, hy1]
        have := hax1n hB0
        have e0 : e + C * (D * e - T) / (1 - C * D) = e := by
          rw [show D * e - T = 0 by linarith]; simp
        rwa [e0] at this
    · -- `y_1 = 0`
      rw [hk] at hya hyb ⊢
      rw [hF0, mul_zero, add_zero]
      have hdiff : y a - y b = T := by
        have : C * (y a - y b) = C * T := by nlinarith
        exact mul_left_cancel₀ hC0.ne' this
      have hya' : y a = (e + T) / 2 := by linarith
      have hyb' : y b = (e - T) / 2 := by linarith
      rw [hya', hyb']; exact hmix
  · exact hx0
  · rw [hA_sum, le_div_iff₀ he, one_mul, ← hy012]; exact hY
  · rw [hB_sum, le_div_iff₀ hκ0, one_mul]
    have := hy012 x
    nlinarith

end Sr2Corner

end Modular
end APSPResearch
