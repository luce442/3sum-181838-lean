/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModZtTri of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModZbSector
import Submission.Egret.ModZtLog
import Submission.Egret.ModZtFlat
import Submission.Egret.ModZtPar
set_option maxHeartbeats 1800000

/-!
# ZbChordTri: the flat chord triangle (ModZt)

**Status (2026-12-14).** `zbChordTri_done : ZbChordTri` and
`modSharePrice_le_done : type_of% @modSharePrice_le` are proved here, through
`modSharePrice_le_of_tri` (ModZbSector).

The route differs slightly from Liu's text. No hull invariance (`h{O,A,B,C} = 1`) and no
barycenter property of `O` is used. The bound `h₀{v₀,v₁,v₂} ≤ h{A,B,C} = 1` follows from
synchronized convexity toward the collapsed placement at `O` alone.

* **T1** (ModZtLog, `zt_logPrices`). The blowup prices on `T_o X` satisfy
  `H'.diagonal (log '' S) ≤ H.diagonal S`. It is applied twice: `X → T_O X`, then
  `T_O X → T_P(T_O X)`.
* **T2** (ModZtPar, `zt_parallel_bound`). At a differentiability point of
  `μ ↦ d(v_k, [vᵢ,vⱼ](μ))²`, the tangent triangle at `P` satisfies the reverse CN inequality.
  Hence `log v_k` lies in the parallel set of the opposite pair `log vᵢ, log vⱼ`.
* **T3/T4** (ModZtFlat, `zt_flat_triangle`). The OAI translation identities give an isometric
  half-plane chart, and OAI's flat diagonal law on it gives price = half-perimeter.
* **T5** (here, `zt_tri_all`). The function `μ ↦ d(v_k, [vᵢ,vⱼ](μ))²` is Lipschitz, so by
  Rademacher it is differentiable on a dense set. A compactness limit finishes the argument.
-/

namespace APSPResearch
namespace Modular

open Filter Topology MeasureTheory
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical

theorem zt_image_fin3 {α : Type*} (g : Fin 3 → α) :
    Finset.univ.image g = {g 0, g 1, g 2} := by
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

section Generic
variable {Y : Type} [MetricSpace Y] (hY : CATZero Y)

/-- The chord triangle at a differentiability point (T1–T4). -/
theorem zt_tri_diff (H1 : SpectralPlacementPrices ℚ Y) (vi vj vk : Y)
    (hp : H1.diagonal {vi, vj, vk} ≤ 1) {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist vk (CATZero.segment hY vi vj μ) ^ 2) f' l) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist vi vk ∧ 0 ≤ q ∧ q ≤ dist vj vk ∧ p + q + dist vi vj ≤ 2 ∧
      (1 - l) * dist (CATZero.segment hY vi vj l) vi ^ 2 +
          l * dist (CATZero.segment hY vi vj l) vj ^ 2 +
          dist (CATZero.segment hY vi vj l) vk ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 := by
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have h1l : 0 ≤ 1 - l := by linarith
  have hub := zt_parallel_bound hY vi vj vk hl0 hl1 hf
  set P := CATZero.segment hY vi vj l with hPdef
  obtain ⟨H2, hH2⟩ := zt_logPrices H1 hY P
  have hW := TangentCone.catZero hY P
  set T := TangentCone.coneData hY P
  set D := dist vi vj
  have hPi : dist P vi = l * D := by rw [dist_comm]; exact CATZero.segment_left hY vi vj hl
  have hPj : dist P vj = (1 - l) * D := CATZero.segment_right hY vi vj hl
  have hni : T.normSq (TangentCone.log hY P vi) = (l * D) ^ 2 := by
    rw [TangentCone.normSq_log, hPi]
  have hnj : T.normSq (TangentCone.log hY P vj) = ((1 - l) * D) ^ 2 := by
    rw [TangentCone.normSq_log, hPj]
  have hnk : T.normSq (TangentCone.log hY P vk) = dist P vk ^ 2 := TangentCone.normSq_log hY P vk
  have hij : dist (TangentCone.log hY P vi) (TangentCone.log hY P vj) = D := by
    have e := TangentCone.log_dist_on_segment hY vi vj (v := l) (s := 0) (u := 1) hl
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [(CATZero.segment_spec hY vi vj).1, (CATZero.segment_spec hY vi vj).2.1] at e
    exact e
  set li := TangentCone.log hY P vi
  set lj := TangentCone.log hY P vj
  set lk := TangentCone.log hY P vk
  set p := dist li lk
  set q := dist lj lk
  have hpi : T.pairing li lk = ((l * D) ^ 2 + dist P vk ^ 2 - p ^ 2) / 2 := by
    unfold ConeData.pairing; rw [hni, hnk]
  have hpj : T.pairing lj lk = (((1 - l) * D) ^ 2 + dist P vk ^ 2 - q ^ 2) / 2 := by
    unfold ConeData.pairing; rw [hnj, hnk]
  have hpij : T.pairing li lj = -(l * (1 - l) * D ^ 2) := by
    unfold ConeData.pairing; rw [hni, hnj, hij]; ring
  set c := T.scale (1 - l) li
  set d := T.scale l lj
  have hop : T.Opposite c d := by
    constructor
    · rw [T.normSq_scale h1l, T.normSq_scale hl0.le, hni, hnj]; ring
    · rw [T.pairing_scale h1l hl0.le, hpij, T.normSq_scale h1l, hni]; ring
  have hlo := T.opposite_pairing hW hop lk
  rw [T.pairing_scale_left h1l, T.pairing_scale_left hl0.le, hpi, hpj] at hlo
  have hpar : T.Parallel c d lk := by
    unfold ConeData.Parallel
    rw [T.pairing_scale_left h1l, T.pairing_scale_left hl0.le, hpi, hpj]
    nlinarith
  have hflat := zt_flat_triangle hW H2 hop hpar (α := 1 / (1 - l)) (β := 1 / l)
    (by positivity) (by positivity)
  have hα : T.scale (1 / (1 - l)) c = li := by
    rw [T.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by
      field_simp [show (1 - l) ≠ 0 by linarith], T.scale_one]
  have hβ : T.scale (1 / l) d = lj := by
    rw [T.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, T.scale_one]
  rw [hα, hβ, hij, dist_comm lk li] at hflat
  have hH := hH2 ![vi, vj, vk]
  rw [zt_image_fin3, zt_image_fin3] at hH
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hH
  have hper : (D + q + p) / 2 ≤ 1 := by rw [← hflat]; exact hH.trans hp
  refine ⟨p, q, dist_nonneg, TangentCone.dist_log_le hY P vi vk, dist_nonneg,
    TangentCone.dist_log_le hY P vj vk, by linarith, ?_⟩
  rw [hPi, hPj]
  nlinarith

/-- **T5. The limit.** The chord triangle at every interior weight. -/
theorem zt_tri_all (H1 : SpectralPlacementPrices ℚ Y) (vi vj vk : Y)
    (hp : H1.diagonal {vi, vj, vk} ≤ 1) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist vi vk ∧ 0 ≤ q ∧ q ≤ dist vj vk ∧ p + q + dist vi vj ≤ 2 ∧
      (1 - l) * dist (CATZero.segment hY vi vj l) vi ^ 2 +
          l * dist (CATZero.segment hY vi vj l) vj ^ 2 +
          dist (CATZero.segment hY vi vj l) vk ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 := by
  set seg := CATZero.segment hY vi vj with hseg
  set D := dist vi vj
  have hsd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ ν ∈ Set.Icc (0 : ℝ) 1,
      dist (seg μ) (seg ν) = |μ - ν| * D := (CATZero.segment_spec hY vi vj).2.2
  -- the clamped squared distance is Lipschitz
  let pr : ℝ → ℝ := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ : ℝ)
  have hpr : ∀ μ, pr μ ∈ Set.Icc (0 : ℝ) 1 := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ).2
  set R := dist vk vi + D
  let g : ℝ → ℝ := fun μ => dist vk (seg (pr μ)) ^ 2
  have hbd : ∀ μ, dist vk (seg (pr μ)) ≤ R := by
    intro μ
    have h0 := hsd (pr μ) (hpr μ) 0 ⟨le_rfl, zero_le_one⟩
    have h00 : seg 0 = vi := (CATZero.segment_spec hY vi vj).1
    rw [h00] at h0
    have ht := dist_triangle vk vi (seg (pr μ))
    have : |pr μ - 0| * D ≤ D := by
      rw [sub_zero, abs_of_nonneg (hpr μ).1]
      exact mul_le_of_le_one_left dist_nonneg (hpr μ).2
    rw [dist_comm vi] at ht
    simp only [R]; linarith
  have hlip : LipschitzWith (2 * R * D).toNNReal g := by
    apply LipschitzWith.of_dist_le'
    intro μ ν
    have hd := hsd (pr μ) (hpr μ) (pr ν) (hpr ν)
    have hp' := Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) (c := μ) (d := ν)
      zero_le_one
    have h1 := abs_dist_sub_le vk vk (seg (pr μ)) |>.trans_eq rfl
    have htri := abs_dist_sub_le (seg (pr μ)) (seg (pr ν)) vk
    rw [dist_comm (seg (pr μ)) vk, dist_comm (seg (pr ν)) vk, hd] at htri
    rw [Real.dist_eq, Real.dist_eq]
    simp only [g]
    have hb1 := hbd μ
    have hb2 := hbd ν
    have hD := dist_nonneg (x := vi) (y := vj)
    rw [sq_sub_sq, abs_mul]
    have hsum : |dist vk (seg (pr μ)) + dist vk (seg (pr ν))| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hdiff : |dist vk (seg (pr μ)) - dist vk (seg (pr ν))| ≤ D * |μ - ν| := by
      calc _ ≤ |pr μ - pr ν| * D := htri
        _ ≤ |μ - ν| * D := mul_le_mul_of_nonneg_right hp' hD
        _ = D * |μ - ν| := mul_comm _ _
    calc _ ≤ (2 * R) * (D * |μ - ν|) :=
          mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = 2 * R * D * |μ - ν| := by ring
  have hae := hlip.ae_differentiableAt (μ := (volume : Measure ℝ))
  -- differentiability points accumulate at `l`
  have hpt : ∀ n : ℕ, ∃ μ, 0 < μ ∧ μ < 1 ∧ |μ - l| < 1 / (n + 1) ∧
      DifferentiableAt ℝ g μ := by
    intro n
    set δ := min (1 / ((n : ℝ) + 1)) (min l (1 - l))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min hl0 (by linarith))
    have hvol : (volume : Measure ℝ) (Set.Ioo (l - δ) (l + δ)) ≠ 0 := by
      rw [Real.volume_Ioo]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    obtain ⟨μ, hμ, hdμ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
      (ae_restrict_of_ae hae)
    have h1 : δ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
    have h2 : δ ≤ l := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ ≤ 1 - l := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨μ, by linarith [hμ.1], by linarith [hμ.2], ?_, hdμ⟩
    rw [abs_lt]; constructor <;> linarith [hμ.1, hμ.2]
  choose μ hμ0 hμ1 hμl hμd using hpt
  have hfd : ∀ n, HasDerivAt (fun ν => dist vk (seg ν) ^ 2) (deriv g (μ n)) (μ n) := by
    intro n
    apply (hμd n).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (hμ0 n) (hμ1 n)] with ν hν
    simp only [g, pr, Set.projIcc_of_mem zero_le_one ⟨hν.1.le, hν.2.le⟩]
  have hpq := fun n => zt_tri_diff hY H1 vi vj vk hp (hμ0 n) (hμ1 n) (hfd n)
  choose p q hp0 hp1 hq0 hq1 hpq2 hineq using hpq
  -- compactness of the polygon
  set Kp : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ dist vi vk ∧ 0 ≤ z.2 ∧ z.2 ≤ dist vj vk ∧
    z.1 + z.2 + D ≤ 2}
  have hKc : IsCompact Kp := by
    apply (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (dist vi vk, dist vj vk))).of_isClosed_subset
    · simp only [Kp, Set.setOf_and]
      refine (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))))
    · rintro z ⟨h1, h2, h3, h4, _⟩
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun n => (p n, q n))
    (fun n => ⟨hp0 n, hp1 n, hq0 n, hq1 n, hpq2 n⟩)
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := haK
  refine ⟨a.1, a.2, ha1, ha2, ha3, ha4, ha5, ?_⟩
  have hμt : Tendsto μ atTop (𝓝 l) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |μ n - l| < 1 / (n + 1) := hμl n
      _ ≤ 1 / (N + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hn 1
      _ < ε := hN
  have hμφ := hμt.comp hφ.tendsto_atTop
  have hsegt : Tendsto (fun n => seg (μ (φ n))) atTop (𝓝 (seg l)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have : Tendsto (fun n => |μ (φ n) - l| * D) atTop (𝓝 (|l - l| * D)) :=
      ((continuous_abs.tendsto _).comp (hμφ.sub_const l)).mul_const D
    rw [sub_self, abs_zero, zero_mul] at this
    refine this.congr fun n => ?_
    exact (hsd _ ⟨(hμ0 _).le, (hμ1 _).le⟩ l ⟨hl0.le, hl1.le⟩).symm
  have hL : Tendsto (fun n => (1 - μ (φ n)) * dist (seg (μ (φ n))) vi ^ 2 +
      μ (φ n) * dist (seg (μ (φ n))) vj ^ 2 + dist (seg (μ (φ n))) vk ^ 2) atTop
      (𝓝 ((1 - l) * dist (seg l) vi ^ 2 + l * dist (seg l) vj ^ 2 + dist (seg l) vk ^ 2)) := by
    refine ((tendsto_const_nhds.sub hμφ).mul ((hsegt.dist tendsto_const_nhds).pow 2)).add
      (hμφ.mul ((hsegt.dist tendsto_const_nhds).pow 2)) |>.add
      ((hsegt.dist tendsto_const_nhds).pow 2)
  have hp1' : Tendsto (fun n => p (φ n)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto _).comp hlim
  have hq1' : Tendsto (fun n => q (φ n)) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto _).comp hlim
  have hRt : Tendsto (fun n => (1 - μ (φ n)) * p (φ n) ^ 2 + μ (φ n) * q (φ n) ^ 2) atTop
      (𝓝 ((1 - l) * a.1 ^ 2 + l * a.2 ^ 2)) :=
    ((tendsto_const_nhds.sub hμφ).mul (hp1'.pow 2)).add (hμφ.mul (hq1'.pow 2))
  exact le_of_tendsto_of_tendsto' hL hRt fun n => hineq (φ n)

end Generic

/-! ## The Zhou placement -/

section Zhou
variable (Z : ZhouPlacement)

theorem zt_sites_eq (i j : Fin 3) (hij : i ≠ j) :
    ({zbSites Z i, zbSites Z j, zbSites Z (zbThird i j)} : Finset Z.X) = {Z.A, Z.B, Z.C} := by
  fin_cases i <;> fin_cases j <;> simp [zbSites, zbThird] at hij ⊢ <;>
    ext w <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

theorem zt_coneSides (O : Z.X) (i j : Fin 3) (hij : i ≠ j) :
    zbConeSides Z O j = dist (zbLog Z O i) (zbLog Z O (zbThird i j)) ∧
      zbConeSides Z O i = dist (zbLog Z O j) (zbLog Z O (zbThird i j)) ∧
      zbConeSides Z O (zbThird i j) = dist (zbLog Z O i) (zbLog Z O j) := by
  fin_cases i <;> fin_cases j <;> simp [zbConeSides, zbThird] at hij ⊢ <;>
    (try exact dist_comm _ _) <;> refine ⟨?_, ?_⟩ <;> first | exact dist_comm _ _ | refine ⟨?_, ?_⟩ <;> exact dist_comm _ _

end Zhou

/-- **R2c-G3b. The flat chord triangle (B.1), proved.** -/
theorem zbChordTri_done : ZbChordTri := by
  intro Z m hm hsum O hO i j hij wi wj hwi hwj
  have hX := zb_catZero Z.X
  obtain ⟨H1, hH1⟩ := zt_logPrices Z.Q (zb_catZero Z.X) O
  set k := zbThird i j
  have hp : H1.diagonal {zbLog Z O i, zbLog Z O j, zbLog Z O k} ≤ 1 := by
    have h := hH1 ![zbSites Z i, zbSites Z j, zbSites Z k]
    rw [zt_image_fin3, zt_image_fin3] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    refine h.trans ?_
    rw [zt_sites_eq Z i j hij]
    exact Z.norm
  have hW : 0 < wi + wj := by linarith
  set l := wj / (wi + wj) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl, div_lt_one hW]; linarith
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpq, hineq⟩ :=
    zt_tri_all (TangentCone.catZero (zb_catZero Z.X) O) H1 _ _ _ hp hl0 hl1
  obtain ⟨sj, si, sk⟩ := zt_coneSides Z O i j hij
  refine ⟨p, q, hp0, sj ▸ hp1, hq0, si ▸ hq1, sk ▸ hpq, ?_⟩
  show _ ≤ _
  have e1 : (wi + wj) * (1 - l) = wi := by rw [hl]; field_simp; ring
  have e2 : (wi + wj) * l = wj := by rw [hl]; field_simp
  set P := CATZero.segment (TangentCone.catZero (zb_catZero Z.X) O) (zbLog Z O i)
    (zbLog Z O j) l
  calc wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
        (wi + wj) * dist P (zbLog Z O k) ^ 2
      = (wi + wj) * ((1 - l) * dist P (zbLog Z O i) ^ 2 + l * dist P (zbLog Z O j) ^ 2 +
          dist P (zbLog Z O k) ^ 2) := by
        rw [show wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
            (wi + wj) * dist P (zbLog Z O k) ^ 2 =
            ((wi + wj) * (1 - l)) * dist P (zbLog Z O i) ^ 2 +
              ((wi + wj) * l) * dist P (zbLog Z O j) ^ 2 +
              (wi + wj) * dist P (zbLog Z O k) ^ 2 by rw [e1, e2]]
        ring
    _ ≤ (wi + wj) * ((1 - l) * p ^ 2 + l * q ^ 2) := mul_le_mul_of_nonneg_left hineq hW.le
    _ = ((wi + wj) * (1 - l)) * p ^ 2 + ((wi + wj) * l) * q ^ 2 := by ring
    _ = wi * p ^ 2 + wj * q ^ 2 := by rw [e1, e2]
end Modular
end APSPResearch
