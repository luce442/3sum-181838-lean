/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZtFlat of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.OAISpec.LinearAlgebra.SpectralBooks.SpectralFlatLaw
import Submission.Egret.OAISpec.LinearAlgebra.SpectralBooks.PlacedDiagonal
import Submission.Egret.OAISpec.LinearAlgebra.SpectralBooks.BinaryJointConvexity
import Submission.Egret.OAISpec.LinearAlgebra.SpectralBooks.TriangleWidth
import Submission.OAI.Geometry.HyperbolicGroups.ConeData
set_option maxHeartbeats 1800000

/-!
# ZbChordTri (T3–T4): the flat half-plane of an axis and its parallel vector (ModZt)

Let `T` be a Euclidean cone structure on a CAT(0) space `W`, `c, d` opposite (`T.Opposite`)
and `x` in their parallel set (`T.Parallel c d x`, i.e. supplementary angles). Then OAI's exact
translation identities (`pairing_translates_same/opposite`) make the map
`(σ, r) ↦ translate_{c or d}(|σ|, r·x)` an isometry from a convex region of `ℂ` (the half-plane
spanned by the Gram data of `c, x`) onto its image (`zt_chart_dist`). This is the gluing of the
two flat sectors (T3).

On that chart OAI's flat diagonal law (`flatDiagonalLaw_chart`) holds for every spectral
placement price, because synchronized convexity holds for every field
(`rawDiagonalJointConvexity`). With `meanWidth_triangle` this gives (T4):

`zt_flat_triangle`: `H.diagonal {α·c, β·d, x}` equals the half-perimeter of that triangle.
-/

namespace APSPResearch
namespace Modular

open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical

section Chart
variable {W : Type*} [MetricSpace W] (T : ConeData W) (hW : CATZero W)

/-- Points of the half-plane spanned by the axis `c, d` and the parallel vector `x`. -/
noncomputable def ztHP (c d x : W) (σ r : ℝ) : W :=
  if 0 ≤ σ then T.translate hW c σ (T.scale r x) else T.translate hW d (-σ) (T.scale r x)

variable {T hW}

theorem zt_pairing_HP {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x)
    {σ r σ' r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    T.pairing (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') =
      r * r' * T.normSq x + (σ * r' + σ' * r) * T.pairing c x + σ * σ' * T.normSq c := by
  have hpx : ∀ {s : ℝ}, 0 ≤ s → T.Parallel c d (T.scale s x) :=
    fun hs => T.parallel_scale hx hs
  have hxx : T.pairing (T.scale r x) (T.scale r' x) = r * r' * T.normSq x := by
    rw [T.pairing_scale hr hr', T.pairing_self]
  have hcx : ∀ {s : ℝ}, 0 ≤ s → T.pairing c (T.scale s x) = s * T.pairing c x :=
    fun hs => T.pairing_scale_right hs _ _
  have hdx' : T.pairing d x = -T.pairing c x := by unfold ConeData.Parallel at hx; linarith
  have hdx : ∀ {s : ℝ}, 0 ≤ s → T.pairing d (T.scale s x) = -(s * T.pairing c x) :=
    fun hs => by rw [T.pairing_scale_right hs, hdx']; ring
  have hop' := ConeData.Opposite.symm T hop
  have hnd : T.normSq d = T.normSq c := hop.1.symm
  unfold ztHP
  rcases le_or_gt 0 σ with hs | hs <;> rcases le_or_gt 0 σ' with hs' | hs'
  · rw [if_pos hs, if_pos hs', T.pairing_translates_same hW hop (hpx hr) (hpx hr') hs hs', hxx, hcx hr, hcx hr']
    ring
  · rw [if_pos hs, if_neg (not_le.mpr hs'),
      T.pairing_translates_opposite hW hop (hpx hr) (hpx hr') hs (by linarith), hxx,
      hcx hr, hcx hr']
    ring
  · rw [if_neg (not_le.mpr hs), if_pos hs',
      T.pairing_comm, T.pairing_translates_opposite hW hop (hpx hr') (hpx hr) hs'
      (by linarith), T.pairing_scale hr' hr, T.pairing_self, hcx hr, hcx hr']
    ring
  · rw [if_neg (not_le.mpr hs), if_neg (not_le.mpr hs'),
      T.pairing_translates_same hW hop' ((hpx hr).symm T) ((hpx hr').symm T)
      (by linarith) (by linarith), hxx, hdx hr, hdx hr', hnd]
    ring

theorem zt_dist_HP {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x)
    {σ r σ' r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    dist (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') ^ 2 =
      (r - r') ^ 2 * T.normSq x + 2 * (σ - σ') * (r - r') * T.pairing c x +
        (σ - σ') ^ 2 * T.normSq c := by
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, zt_pairing_HP hop hx hr hr',
    zt_pairing_HP hop hx hr hr, zt_pairing_HP hop hx hr' hr']
  ring

/-- Cauchy–Schwarz in a cone (the triangle inequality through the vertex). -/
theorem zt_pairing_sq_le (x y : W) : T.pairing x y ^ 2 ≤ T.normSq x * T.normSq y := by
  have h1 := dist_triangle x T.vertex y
  have h2 := abs_dist_sub_le x y T.vertex
  have hx := dist_nonneg (x := T.vertex) (y := x)
  have hy := dist_nonneg (x := T.vertex) (y := y)
  rw [dist_comm x T.vertex] at h1 h2
  rw [dist_comm y T.vertex] at h2
  have h2' := abs_le.mp h2
  unfold ConeData.pairing ConeData.normSq
  set a := dist T.vertex x
  set b := dist T.vertex y
  set e := dist x y
  have he := dist_nonneg (x := x) (y := y)
  have hlo : (a - b) ^ 2 ≤ e ^ 2 := by nlinarith
  have hhi : e ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hx hy]

end Chart

/-! ## The Euclidean model in `ℂ` -/

/-- The model of `σ·c + r·x` for Gram data `(nc, π, nx)`. -/
noncomputable def ztL (nc p nx σ r : ℝ) : ℂ :=
  ⟨σ * Real.sqrt nc + r * (p / Real.sqrt nc),
    r * Real.sqrt (nx - (p / Real.sqrt nc) ^ 2)⟩

theorem ztL_sub (nc p nx σ r σ' r' : ℝ) :
    ztL nc p nx σ r - ztL nc p nx σ' r' = ztL nc p nx (σ - σ') (r - r') := by
  apply Complex.ext <;> simp [ztL] <;> ring

theorem ztL_comb (nc p nx σ r σ' r' a b : ℝ) :
    a • ztL nc p nx σ r + b • ztL nc p nx σ' r' = ztL nc p nx (a * σ + b * σ') (a * r + b * r') := by
  apply Complex.ext <;> simp [ztL] <;> ring

theorem ztL_norm_sq {nc p nx : ℝ} (hc : 0 ≤ nc) (hx : 0 ≤ nx) (hcs : p ^ 2 ≤ nc * nx)
    (a b : ℝ) : ‖ztL nc p nx a b‖ ^ 2 = b ^ 2 * nx + 2 * a * b * p + a ^ 2 * nc := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [ztL]
  rcases eq_or_lt_of_le hc with h0 | hpos
  · subst h0
    have hp : p = 0 := by nlinarith [sq_nonneg p]
    subst hp
    simp only [Real.sqrt_zero, div_zero, mul_zero, add_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [show b * Real.sqrt nx * (b * Real.sqrt nx) = b ^ 2 * (Real.sqrt nx) ^ 2 by ring,
      Real.sq_sqrt hx]
  · have hs := Real.sqrt_pos.mpr hpos
    have hss := Real.sq_sqrt hpos.le
    have hq : (p / Real.sqrt nc) ^ 2 ≤ nx := by
      rw [div_pow, hss, div_le_iff₀ hpos]; linarith
    have hr := Real.sq_sqrt (sub_nonneg.mpr hq)
    have hm : Real.sqrt nc * (p / Real.sqrt nc) = p := by field_simp
    have e1 : (a * Real.sqrt nc + b * (p / Real.sqrt nc)) *
        (a * Real.sqrt nc + b * (p / Real.sqrt nc)) =
        a ^ 2 * (Real.sqrt nc) ^ 2 + 2 * a * b * (Real.sqrt nc * (p / Real.sqrt nc)) +
          b ^ 2 * (p / Real.sqrt nc) ^ 2 := by ring
    have e2 : b * Real.sqrt (nx - (p / Real.sqrt nc) ^ 2) *
        (b * Real.sqrt (nx - (p / Real.sqrt nc) ^ 2)) =
        b ^ 2 * (Real.sqrt (nx - (p / Real.sqrt nc) ^ 2)) ^ 2 := by ring
    rw [e1, e2, hr, hss, hm]
    ring

section Flat
variable {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}

/-- **T3. Gluing.** The half-plane chart: an isometry from a convex subset of `ℂ`. -/
theorem zt_chart {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x) :
    ∃ (C : Set ℂ) (e : ℂ → W), Convex ℝ C ∧
      (∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) ∧
      ∀ σ r, 0 ≤ r → ztL (T.normSq c) (T.pairing c x) (T.normSq x) σ r ∈ C ∧
        e (ztL (T.normSq c) (T.pairing c x) (T.normSq x) σ r) = ztHP T hW c d x σ r := by
  set nc := T.normSq c
  set p := T.pairing c x
  set nx := T.normSq x
  have hcs : p ^ 2 ≤ nc * nx := zt_pairing_sq_le c x
  have hnc : 0 ≤ nc := T.normSq_nonneg c
  have hnx : 0 ≤ nx := T.normSq_nonneg x
  let C : Set ℂ := {u | ∃ σ r, 0 ≤ r ∧ ztL nc p nx σ r = u}
  let e : ℂ → W := fun u => if hu : ∃ σ r, 0 ≤ r ∧ ztL nc p nx σ r = u then
    ztHP T hW c d x hu.choose hu.choose_spec.choose else T.vertex
  -- both distances are the same quadratic form
  have key : ∀ σ r σ' r', 0 ≤ r → 0 ≤ r' →
      dist (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') =
        dist (ztL nc p nx σ r) (ztL nc p nx σ' r') := by
    intro σ r σ' r' hr hr'
    have h1 := zt_dist_HP (T := T) (hW := hW) hop hx (σ := σ) (σ' := σ') hr hr'
    have h2 := ztL_norm_sq hnc hnx hcs (σ - σ') (r - r')
    rw [← ztL_sub, ← dist_eq_norm] at h2
    have : dist (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') ^ 2 =
        dist (ztL nc p nx σ r) (ztL nc p nx σ' r') ^ 2 := by rw [h1, h2]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num)).mp this
  have he : ∀ σ r, 0 ≤ r → e (ztL nc p nx σ r) = ztHP T hW c d x σ r := by
    intro σ r hr
    have hu : ∃ σ' r', 0 ≤ r' ∧ ztL nc p nx σ' r' = ztL nc p nx σ r := ⟨σ, r, hr, rfl⟩
    simp only [e, dif_pos hu]
    apply dist_eq_zero.mp
    rw [key _ _ _ _ hu.choose_spec.choose_spec.1 hr, hu.choose_spec.choose_spec.2, dist_self]
  refine ⟨C, e, ?_, ?_, fun σ r hr => ⟨⟨σ, r, hr, rfl⟩, he σ r hr⟩⟩
  · rintro u ⟨σ, r, hr, rfl⟩ v ⟨σ', r', hr', rfl⟩ a b ha hb _
    exact ⟨a * σ + b * σ', a * r + b * r', by positivity, (ztL_comb ..).symm⟩
  · rintro u ⟨σ, r, hr, rfl⟩ v ⟨σ', r', hr', rfl⟩
    rw [he σ r hr, he σ' r' hr', key _ _ _ _ hr hr']

theorem zt_HP_axis_pos {c d x : W} {α : ℝ} (hα : 0 ≤ α) :
    ztHP T hW c d x α 0 = T.scale α c := by
  simp only [ztHP, if_pos hα, ConeData.translate, T.scale_zero]
  rw [T.add_comm, T.add_vertex]

theorem zt_HP_axis_neg {c d x : W} {β : ℝ} (hβ : 0 ≤ β) :
    ztHP T hW c d x (-β) 0 = T.scale β d := by
  rcases eq_or_lt_of_le hβ with h0 | hpos
  · subst h0
    rw [neg_zero, zt_HP_axis_pos le_rfl, T.scale_zero, T.scale_zero]
  · simp only [ztHP, if_neg (show ¬ (0 ≤ -β) by linarith), ConeData.translate, T.scale_zero,
      neg_neg]
    rw [T.add_comm, T.add_vertex]

theorem zt_HP_x {c d x : W} : ztHP T hW c d x 0 1 = x := by
  simp only [ztHP, if_pos le_rfl, ConeData.translate, T.scale_one, T.scale_zero]
  exact T.add_vertex hW x

/-- **T4. Flat law on the half-plane.** For every spectral placement price on `W`, the
triangle `α·c, β·d, x` has price equal to its half-perimeter. -/
theorem zt_flat_triangle (hW : CATZero W) {K : Type*} [Field K] (H : SpectralPlacementPrices K W)
    {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    H.diagonal {T.scale α c, T.scale β d, x} =
      (dist (T.scale α c) (T.scale β d) + dist (T.scale β d) x + dist x (T.scale α c)) / 2 := by
  obtain ⟨C, e, hC, hiso, hmem⟩ := zt_chart (T := T) (hW := hW) hop hx
  set L := ztL (T.normSq c) (T.pairing c x) (T.normSq x)
  obtain ⟨h1, e1⟩ := hmem α 0 le_rfl
  obtain ⟨h2, e2⟩ := hmem (-β) 0 le_rfl
  obtain ⟨h3, e3⟩ := hmem 0 1 zero_le_one
  rw [zt_HP_axis_pos hα] at e1
  rw [zt_HP_axis_neg hβ] at e2
  rw [zt_HP_x] at e3
  have hjoint : H.JointlyConvexDiagonal hW :=
    H.jointlyConvexDiagonal_of_raw hW (SiteTensor.rawDiagonalJointConvexity K)
  have hS : ({L α 0, L (-β) 0, L 0 1} : Finset ℂ).Nonempty := Finset.insert_nonempty _ _
  have hSC : (({L α 0, L (-β) 0, L 0 1} : Finset ℂ) : Set ℂ) ⊆ C := by
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hlaw := H.flatDiagonalLaw_chart hW hjoint hC hiso _ hS hSC
  rw [meanWidth_triangle] at hlaw
  have himg : ({L α 0, L (-β) 0, L 0 1} : Finset ℂ).image e =
      {T.scale α c, T.scale β d, x} := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, e1, e2, e3]
  rw [himg] at hlaw
  rw [hlaw, ← hiso _ h1 _ h2, ← hiso _ h2 _ h3, ← hiso _ h3 _ h1, e1, e2, e3]

end Flat

end Modular
end APSPResearch
