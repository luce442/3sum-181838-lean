/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZbSector of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZbChord
set_option maxHeartbeats 1800000

/-!
# R2c-G3a: flat sectors in a CAT(0) Euclidean cone (ModZb)

`zb_sector`: in a CAT(0) space with a Euclidean cone structure (OAI `ConeData`), the
`λ`-point `P` of a geodesic `[x, y]` has the Euclidean pairings:
`⟨P,x⟩ = (1-λ)|x|² + λ⟨x,y⟩`, `⟨P,y⟩ = (1-λ)⟨x,y⟩ + λ|y|²`,
`|P|² = (1-λ)²|x|² + 2λ(1-λ)⟨x,y⟩ + λ²|y|²`.
The proof applies the CN inequality at the base points `s·x` for every `s ≥ 0`. The
`s`-coefficient gives `|P|² ≥` the Euclidean value, and `s = 0` gives `≤`.

So `ZbSectorChord` reduces to the open flat chord-triangle statement `ZbChordTri` at this
`P`. That statement needs tangent prices, the flat half-plane and the flat law.
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI OAI.HyperbolicObstruction

theorem zb_affine_le (a b c e : ℝ) (h : ∀ s : ℝ, 0 ≤ s → a + s * b ≤ c + s * e) : b ≤ e := by
  by_contra hlt
  push Not at hlt
  have hbe : 0 < b - e := by linarith
  set s := (|c - a| + 1) / (b - e)
  have hs : 0 ≤ s := by positivity
  have := h s hs
  have k : s * (b - e) = |c - a| + 1 := div_mul_cancel₀ _ hbe.ne'
  have : c - a ≤ |c - a| := le_abs_self _
  nlinarith

theorem zb_sector {Y : Type*} [MetricSpace Y] (T : ConeData Y) (hT : CATZero Y) (x y : Y)
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    T.pairing (CATZero.segment hT x y l) x = (1 - l) * T.normSq x + l * T.pairing x y ∧
      T.pairing (CATZero.segment hT x y l) y = (1 - l) * T.pairing x y + l * T.normSq y ∧
      T.normSq (CATZero.segment hT x y l) =
        (1 - l) ^ 2 * T.normSq x + 2 * l * (1 - l) * T.pairing x y + l ^ 2 * T.normSq y := by
  set P := CATZero.segment hT x y l
  obtain ⟨g0, g1, gd⟩ := CATZero.segment_spec hT x y
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0, hl1⟩
  have hPx : dist P x = l * dist x y := by
    have := gd l hl 0 ⟨le_refl _, zero_le_one⟩
    rw [g0] at this; rw [this, sub_zero, abs_of_nonneg hl0]
  have hPy : dist P y = (1 - l) * dist x y := by
    have := gd l hl 1 ⟨zero_le_one, le_refl _⟩
    rw [g1] at this; rw [this, abs_of_nonpos (by linarith)]; ring
  set nx := T.normSq x
  set ny := T.normSq y
  set nP := T.normSq P
  set D := dist x y
  have hxy : D ^ 2 = nx + ny - 2 * T.pairing x y := by
    simp only [D, nx, ny, ConeData.pairing]; ring
  -- distances from `s • x`
  have dsP : ∀ s : ℝ, 0 ≤ s → dist (T.scale s x) P ^ 2 = (s ^ 2 - s) * nx + (1 - s) * nP + s * (l * D) ^ 2 := by
    intro s hs
    have := T.radial_metric s 1 hs zero_le_one x P
    rw [T.scale_one] at this
    rw [this, dist_comm x P, hPx]; simp only [nx, nP, ConeData.normSq]; ring
  have dsx : ∀ s : ℝ, 0 ≤ s → dist (T.scale s x) x ^ 2 = (s ^ 2 - s) * nx + (1 - s) * nx := by
    intro s hs
    have := T.radial_metric s 1 hs zero_le_one x x
    rw [T.scale_one] at this
    rw [this, dist_self]; simp only [nx, ConeData.normSq]; ring
  have dsy : ∀ s : ℝ, 0 ≤ s → dist (T.scale s x) y ^ 2 = (s ^ 2 - s) * nx + (1 - s) * ny + s * D ^ 2 := by
    intro s hs
    have := T.radial_metric s 1 hs zero_le_one x y
    rw [T.scale_one] at this
    rw [this]; simp only [nx, ny, ConeData.normSq]; ring
  have cn : ∀ s : ℝ, 0 ≤ s → nP + s * (-nx - nP + l ^ 2 * D ^ 2) ≤
      ((1 - l) * nx + l * ny - l * (1 - l) * D ^ 2) +
        s * (-(2 - l) * nx - l * ny + l * D ^ 2) := by
    intro s hs
    have := CATZero.segment_cn hT x y (T.scale s x) hl
    rw [dsP s hs, dsx s hs, dsy s hs] at this
    nlinarith
  have hge := zb_affine_le _ _ _ _ cn
  have hle := cn 0 le_rfl
  simp only [zero_mul, add_zero] at hle
  have hnP : nP = (1 - l) * nx + l * ny - l * (1 - l) * D ^ 2 := by linarith
  have pPx : T.pairing P x = (nP + nx - (l * D) ^ 2) / 2 := by
    have e := congrArg (· ^ 2) hPx
    simp only [ConeData.pairing, nP, nx]; linarith
  have pPy : T.pairing P y = (nP + ny - ((1 - l) * D) ^ 2) / 2 := by
    have e := congrArg (· ^ 2) hPy
    simp only [ConeData.pairing, nP, ny]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [pPx, hnP]; linear_combination (-l / 2) * hxy
  · rw [pPy, hnP]; linear_combination (-(1 - l) / 2) * hxy
  · rw [hnP]; linear_combination (-(l * (1 - l))) * hxy

/-- **R2c-G3b (open): the flat chord triangle (B.1).** Let `P` be the `wⱼ/W`-point of the
cone chord `[vᵢ,vⱼ]`. The three logarithms at `P` span a flat half-plane. Their triangle has
price at most 1 (`h₀({o,v₀,v₁,v₂}) ≤ 1`), so by the flat law its perimeter is at most 2. Its
sides are `p ≤ d_j` and `q ≤ dᵢ`, and the zero weighted mean gives the variance inequality. -/
def ZbChordTri : Prop :=
  ∀ (Z : ZhouPlacement) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 → ∀ O : Z.X,
      (∀ Y : Z.X, ∑ i, m i * dist O (zbSites Z i) ^ 2 ≤ ∑ i, m i * dist Y (zbSites Z i) ^ 2) →
      ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
        ∃ p q : ℝ, 0 ≤ p ∧ p ≤ zbConeSides Z O j ∧ 0 ≤ q ∧ q ≤ zbConeSides Z O i ∧
          p + q + zbConeSides Z O (zbThird i j) ≤ 2 ∧
          (let P := CATZero.segment (TangentCone.catZero (zb_catZero Z.X) O) (zbLog Z O i)
              (zbLog Z O j) (wj / (wi + wj))
           wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
              (wi + wj) * dist P (zbLog Z O (zbThird i j)) ^ 2 ≤ wi * p ^ 2 + wj * q ^ 2)

/-- **The sector-and-chord statement from the chord triangle (proved).** -/
theorem zbSectorChord_of_tri (hT : ZbChordTri) : ZbSectorChord := by
  intro Z m hm hsum O hO i j hij wi wj hwi hwj
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hc⟩ := hT Z m hm hsum O hO i j hij wi wj hwi hwj
  set C := TangentCone.coneData (zb_catZero Z.X) O
  set W := wi + wj with hW
  have hW0 : 0 < W := by linarith
  set l := wj / W
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [div_le_one hW0]; linarith
  have h1l : 1 - l = wi / W := by simp only [l]; field_simp; ring
  obtain ⟨s1, s2, s3⟩ := zb_sector C (TangentCone.catZero (zb_catZero Z.X) O) (zbLog Z O i)
    (zbLog Z O j) l hl0 hl1
  have hn : ∀ a, C.normSq (zbLog Z O a) = zbRad Z O a ^ 2 := fun a => TangentCone.normSq_log _ _ _
  have hG : C.pairing (zbLog Z O i) (zbLog Z O j) = zbG (zbRad Z O) (zbConeSides Z O) i j :=
    (zbG_pairing Z O i j).symm
  simp only [hn, hG, h1l] at s1 s2 s3
  refine ⟨_, ?_, ?_, ?_, p, q, hp0, hp, hq0, hq, hpq, hc⟩
  · rw [s1]; simp only [l]; field_simp
  · rw [s2]; simp only [l]; field_simp
  · rw [s3]; simp only [l]; field_simp
end Modular
end APSPResearch
