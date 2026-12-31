/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2Edges of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound5
set_option maxHeartbeats 1800000

/-!
# the cap checker: the three-face argument for the short side (ModSr2Edges)

Reference: `edges.md` (this replaces the short-axis lift of `cap.md` §5).

Orientation: the minus case `a = 2, b' = 0` with `X' = s₂ − s₀ < 0`, `H₀ = −X'`, and
`B₀ = X' + D(1 − e) < 0`. Coordinates `(y, v, x) = (x₀, x₁, x₂)`, `q = 1 − v`,
`u = (x − y + H₀)/q`, `Y = x + y + v − e`.

A *contact* (`Sr2EdFeas`) satisfies `Y ≥ 0`, `Y ≥ c(F(u) − d)` (the angular bound (5), `F` =
`sr2PlF`) and `Y ≥ C(u − D)` (the plane (6)). `sr2Ed_main` proves (7) for every contact from the
old tests (long axis, mixed on `x₁ = 0`, `y`-axis, mixed at `(p, e − p)`), the iteration guards
and the two new tests at `(0, 0, V)` and `(0, b₀, v₀)`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Edges

/-- `Φ` in the coordinates `(y, v, x) = (x₀, x₁, x₂)`. -/
noncomputable def sr2Phi3 (s t W : Fin 3 → ℝ) (e y v x : ℝ) : ℝ :=
  (1 - W 0) * srF (s 0) e (t 0) y + (1 - W 1) * srF (s 1) e (t 1) v +
    (1 - W 2) * srF (s 2) e (t 2) x

theorem sr2Phi3_eq (s t W : Fin 3 → ℝ) (e : ℝ) (z : Fin 3 → ℝ) :
    sr2Phi s t W e z = sr2Phi3 s t W e (z 0) (z 1) (z 2) := by
  simp [sr2Phi, sr2Phi3, Fin.sum_univ_three]

variable {s t W : Fin 3 → ℝ} {e : ℝ}

theorem sr2Phi3_mono (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {y v x y' v' x' : ℝ} (hy : 0 ≤ y') (hv : 0 ≤ v') (hx : 0 ≤ x')
    (hyy : y' ≤ y) (hvv : v' ≤ v) (hxx : x' ≤ x) :
    sr2Phi3 s t W e y' v' x' ≤ sr2Phi3 s t W e y v x := by
  unfold sr2Phi3
  have m := fun i (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) =>
    mul_le_mul_of_nonneg_left (srF_monoOn (s := s i) he (ht i) ha (ha.trans hab) hab)
      (by linarith [hW i] : (0:ℝ) ≤ 1 - W i)
  linarith [m 0 y' y hy hyy, m 1 v' v hv hvv, m 2 x' x hx hxx]

theorem sr2Phi3_conc (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {y1 v1 x1 y2 v2 x2 θ : ℝ} (hy1 : 0 ≤ y1) (hv1 : 0 ≤ v1) (hx1 : 0 ≤ x1)
    (hy2 : 0 ≤ y2) (hv2 : 0 ≤ v2) (hx2 : 0 ≤ x2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : 1 ≤ sr2Phi3 s t W e y1 v1 x1) (h2 : 1 ≤ sr2Phi3 s t W e y2 v2 x2) :
    1 ≤ sr2Phi3 s t W e (θ * y1 + (1 - θ) * y2) (θ * v1 + (1 - θ) * v2)
      (θ * x1 + (1 - θ) * x2) := by
  have c := fun i (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    (srF_concaveOn (s := s i) he (ht i)).2 (show a ∈ Set.Ici (0:ℝ) from ha)
      (show b ∈ Set.Ici (0:ℝ) from hb) hθ0 (by linarith : (0:ℝ) ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at c
  have m := fun i (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    mul_le_mul_of_nonneg_left (c i a b ha hb) (by linarith [hW i] : (0:ℝ) ≤ 1 - W i)
  unfold sr2Phi3 at h1 h2 ⊢
  nlinarith [m 0 y1 y2 hy1 hy2, m 1 v1 v2 hv1 hv2, m 2 x1 x2 hx1 hx2]

/-- A point dominating a point of the segment between two good points is good. -/
theorem sr2Phi3_seg (he : 0 < e) (ht : ∀ i, 0 < t i) (hW : ∀ i, W i ≤ 1)
    {y1 v1 x1 y2 v2 x2 θ y v x : ℝ} (hy1 : 0 ≤ y1) (hv1 : 0 ≤ v1) (hx1 : 0 ≤ x1)
    (hy2 : 0 ≤ y2) (hv2 : 0 ≤ v2) (hx2 : 0 ≤ x2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : 1 ≤ sr2Phi3 s t W e y1 v1 x1) (h2 : 1 ≤ sr2Phi3 s t W e y2 v2 x2)
    (hy : θ * y1 + (1 - θ) * y2 ≤ y) (hv : θ * v1 + (1 - θ) * v2 ≤ v)
    (hx : θ * x1 + (1 - θ) * x2 ≤ x) :
    1 ≤ sr2Phi3 s t W e y v x := by
  have h := sr2Phi3_conc he ht hW hy1 hv1 hx1 hy2 hv2 hx2 hθ0 hθ1 h1 h2
  have hθ' : 0 ≤ 1 - θ := by linarith
  exact h.trans (sr2Phi3_mono he ht hW (by positivity) (by positivity) (by positivity) hy hv hx)

/-- The hypotheses of `edges.md` (minus case, `X' = −H₀ < 0`, `B₀ < 0`) as real statements.
`dst` is `d_*`, `V` the iterated intercept (with the fixed-point property `hfix`, see
`sr2Ed_fix_of_iter`), `p = (H₀ − D(1 − e))/(1 + D)`. -/
structure Sr2EdHyp (s t W : Fin 3 → ℝ) (e c C D U α d H0 dst b0 V v0 : ℝ) : Prop where
  he : 0 < e
  hs : ∀ i, e < s i
  hs1 : s 1 = 1
  ht : ∀ i, t i = 2 * s i - e
  hW : ∀ i, W i ≤ 1
  hc : 0 < c
  hC0 : 0 < C
  hC1 : C < 1
  hD0 : -1 < D
  hD1 : D < 1
  hU : 0 < U
  hα : 0 ≤ α
  hH0 : 0 < H0
  hT0 : -e < -H0 + D
  hT1 : -H0 + D < e
  hB0 : -H0 + D - D * e < 0
  hsplit : (d < 0 ∧ C = c ∧ 1 ≤ U ∧ D = d / U ∧ dst = d ∧ b0 = H0 ∧
      v0 ≤ (e - H0 - c * d) / (1 - c * d)) ∨
    (dst = D ∧ b0 = (H0 - D * (1 - e)) / (1 + D) ∧ 0 ≤ D)
  hV : e < V
  hqC : C < 1 - V
  hqH : C * H0 < (1 - V) ^ 2
  hguard : C + H0 ≤ 1 - e + C * dst
  hfix : V ≤ e + C * (H0 / (1 - V) - dst)
  hv0 : v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2)
  hv00 : 0 < v0
  tA : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (e + C * (e - (-H0 + D)) / (1 - C))
  tB : W 0 ≤ 0
  tM : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) ((e + (-H0 + D)) / 2) +
    (1 - W 0) * srF (s 0) e (t 0) ((e - (-H0 + D)) / 2)
  tP : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) ((H0 - D * (1 - e)) / (1 + D)) +
    (1 - W 1) * srF (s 1) e (t 1) (e - (H0 - D * (1 - e)) / (1 + D))
  tV : 1 ≤ (1 - W 1) * srF (s 1) e (t 1) V
  tv0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) b0 + (1 - W 1) * srF (s 1) e (t 1) v0

/-- A contact in the coordinates `(y, v, x)`. -/
def Sr2EdFeas (e c C D U α d H0 y v x : ℝ) : Prop :=
  0 ≤ y ∧ 0 ≤ v ∧ 0 ≤ x ∧ v < 1 ∧ 0 ≤ x + y + v - e ∧
    c * (sr2PlF U α ((x - y + H0) / (1 - v)) - d) ≤ x + y + v - e ∧
    C * ((x - y + H0) / (1 - v) - D) ≤ x + y + v - e

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

theorem Sr2EdHyp.ht0 (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) :
    0 < t i := by rw [h.ht i]; linarith [h.hs i, h.he]

theorem Sr2EdHyp.F0 (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) :
    srF (s i) e (t i) 0 = 0 := sr2F_zero _ _ _ (h.he.trans (h.hs i)).le

theorem Sr2EdHyp.Fnn (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ (1 - W i) * srF (s i) e (t i) u := by
  apply mul_nonneg (by linarith [h.hW i])
  rw [← h.F0 i]; exact srF_monoOn h.he (h.ht0 i) (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_refl (0:ℝ)) hu hu

theorem Sr2EdHyp.Fmono (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) (i : Fin 3) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : srF (s i) e (t i) a ≤ srF (s i) e (t i) b :=
  srF_monoOn h.he (h.ht0 i) (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from ha.trans hab) hab

theorem Sr2EdHyp.e_lt (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : e < 1 := by
  have := h.hs 1; rwa [h.hs1] at this

theorem Sr2EdHyp.pdef_pos (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) :
    0 < (H0 - D * (1 - e)) / (1 + D) ∧ (H0 - D * (1 - e)) / (1 + D) < e := by
  have h1 := h.hB0; have h2 := h.hD0; have h3 := h.hT0
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem Sr2EdHyp.b0_pos (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : 0 < b0 := by
  rcases h.hsplit with ⟨-, -, -, -, -, hb, -⟩ | ⟨-, hb, -⟩
  · rw [hb]; exact h.hH0
  · rw [hb]; exact h.pdef_pos.1

theorem Sr2EdHyp.b0_le (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : b0 ≤ H0 := by
  rcases h.hsplit with ⟨-, -, -, -, -, hb, -⟩ | ⟨-, hb, hD⟩
  · rw [hb]
  · rw [hb, div_le_iff₀ (by linarith [h.hD0])]
    have := h.e_lt
    nlinarith [mul_nonneg hD (by linarith [h.hH0] : (0:ℝ) ≤ H0 + 1 - e)]

theorem Sr2EdHyp.V_lt (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : V < 1 := by
  linarith [h.hqC, h.hC0]

/-- `Y ≥ C(u − d_*)` for `u ≥ 0`. -/
theorem Sr2EdHyp.dstar (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {u Y : ℝ}
    (hu : 0 ≤ u) (hF : c * (sr2PlF U α u - d) ≤ Y) (hP : C * (u - D) ≤ Y) :
    C * (u - dst) ≤ Y := by
  rcases h.hsplit with ⟨-, hCc, -, -, hds, -, -⟩ | ⟨hds, -, -⟩
  · rw [hds, hCc]
    have : u ≤ sr2PlF U α u := by
      unfold sr2PlF; split_ifs with h0
      · have : u = 0 := le_antisymm h0 hu
        rw [this]; simp
      · nlinarith [h.hα, pow_nonneg hu 3]
    nlinarith [h.hc]
  · rw [hds]; exact hP

/-- `d_* ≤ D`. -/
theorem Sr2EdHyp.dst_le (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) : dst ≤ D := by
  rcases h.hsplit with ⟨hd, -, hU1, hDd, hds, -, -⟩ | ⟨hds, -, -⟩
  · rw [hds, hDd, le_div_iff₀ h.hU]; nlinarith
  · rw [hds]

/-- **Face `v ≥ V`.** -/
theorem Sr2EdHyp.faceV (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v x : ℝ}
    (hy : 0 ≤ y) (hx : 0 ≤ x) (hv : V ≤ v) : 1 ≤ sr2Phi3 s t W e y v x := by
  have hVv := mul_le_mul_of_nonneg_left (h.Fmono 1 (h.he.trans h.hV).le hv)
    (by linarith [h.hW 1] : (0:ℝ) ≤ 1 - W 1)
  unfold sr2Phi3
  linarith [h.Fnn 0 hy, h.Fnn 2 hx, h.tV]

/-- **Face `v = 0`**: the original two planes without the short intercept. -/
theorem Sr2EdHyp.face0 (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y 0 x) : 1 ≤ sr2Phi3 s t W e y 0 x := by
  obtain ⟨hy, -, hx, -, hY, -, hP⟩ := hf
  set W' : Fin 3 → ℝ := ![W 0, 0, W 2]
  have hW' : ∀ i, W' i ≤ 1 := fun i => by
    fin_cases i <;> simp [W'] <;> linarith [h.hW 0, h.hW 2]
  have hp := h.pdef_pos
  have key := sr2Corner_basic s t W' e (-H0) C D (a := 2) (b := 0) (by decide) (by decide)
    (by decide) h.he h.hs h.ht hW' h.hC0 h.hC1 h.hD0 h.hD1 h.hT0 h.hT1
    (by simpa [W'] using h.tA) (by simpa [W'] using h.tB)
    (fun hB => absurd hB (by linarith [h.hB0]))
    (fun _ => by
      norm_num [W']
      have hz : 0 ≤ C * (D * e - (-H0 + D)) / (1 - C * D) :=
        div_nonneg (mul_nonneg h.hC0.le (by linarith [h.hB0]))
          (by nlinarith [h.hC0, h.hC1, h.hD0, h.hD1])
      have hm := h.Fmono 1 h.he.le (by linarith :
        e ≤ e + C * (D * e - (-H0 + D)) / (1 - C * D))
      rw [sr2F_e _ _ _ h.he (h.ht 1) (h.hs 1).le] at hm
      exact hm)
    (by simpa [W'] using h.tM)
    (fun hB => absurd hB (by linarith [h.hB0]))
    (fun _ => by
      norm_num [W']
      have ep : (D * e - (-H0 + D)) / (1 + D) = (H0 - D * (1 - e)) / (1 + D) := by ring_nf
      rw [ep]
      set pp := (H0 - D * (1 - e)) / (1 + D)
      have hm := sr2Corner_mixed (s 0) (s 1) e (t 0) (t 1) pp 0 0 h.he (h.ht 0) (h.ht 1)
        (h.ht0 0) (h.ht0 1) hp.1 hp.2 (by norm_num) (by norm_num) (by
          apply div_nonneg _ (by have := h.ht0 1; have := hp.1; positivity)
          have := h.ht0 0; have := h.ht0 1; have := hp.1; simp; positivity)
      simp only [sub_zero, one_mul] at hm
      have hF0nn : 0 ≤ srF (s 0) e (t 0) pp := by
        rw [← h.F0 0]; exact h.Fmono 0 le_rfl hp.1.le
      nlinarith [h.tB])
    ![y, 0, x] (fun i => by fin_cases i <;> simp [hy, hx]) (by simp; linarith)
    (by
      simp
      have : (x - y + H0) / (1 - 0) = x - y + H0 := by simp
      rw [this] at hP; linarith)
  rw [sr2Phi3_eq] at key
  simpa [sr2Phi3, W', h.F0 1] using key

end

/-- Convexity of `1/(q − C)` along the chord, in the form used by the `y = 0` face. -/
private theorem sr2Ed_inv_convex {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    1 / ((1 - l) * a + l * b) ≤ (1 - l) / a + l / b := by
  have hr : 0 < (1 - l) * a + l * b := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp [ha]
    · nlinarith
  rw [div_le_iff₀ hr]
  have e1 : ((1 - l) / a + l / b) * ((1 - l) * a + l * b) =
      (1 - l) ^ 2 + l ^ 2 + l * (1 - l) * (a / b + b / a) := by
    field_simp; ring
  have e2 : 2 ≤ a / b + b / a := by
    rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  rw [e1]
  nlinarith [mul_nonneg hl0 (by linarith : (0:ℝ) ≤ 1 - l)]

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Face `y = 0`** (`edges.md`, first bullet). -/
theorem Sr2EdHyp.faceY (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {v x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 0 v x) (hvV : v ≤ V) : 1 ≤ sr2Phi3 s t W e 0 v x := by
  obtain ⟨-, hv, hx, hv1, hY, hF, hP⟩ := hf
  have hC0 := h.hC0; have hC1 := h.hC1; have hH0 := h.hH0; have hqC := h.hqC
  set qs := 1 - V with hqs
  set q := 1 - v with hq
  have hqq : qs ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  set A := 1 - e + C * dst with hA
  set K := C * (A - C - H0) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC0.le (by linarith [h.hguard])
  -- the active lower bound `x (q − C) ≥ q² − A q + C H0`
  have hu : 0 ≤ (x - 0 + H0) / q := div_nonneg (by linarith) hq0.le
  have hds := h.dstar hu hF hP
  have hx1 : q ^ 2 - A * q + C * H0 ≤ x * (q - C) := by
    have h1 : C * ((x - 0 + H0) / q) * q = C * (x + H0) := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hds hq0.le
    have hvq : v = 1 - q := by linarith
    rw [hvq] at h2
    nlinarith [h1, h2]
  -- `φ(q) = q + C − A − K/(q − C) ≤ x`
  have hφ : q + C - A - K / (q - C) ≤ x := by
    have hqC' : 0 < q - C := by linarith
    have : q + C - A - K / (q - C) = (q ^ 2 - A * q + C * H0) / (q - C) := by
      field_simp; ring
    rw [this, div_le_iff₀ hqC']; exact hx1
  -- chord in `λ = v / V`
  have hV0 : 0 < V := h.he.trans h.hV
  set l := v / V with hl
  have hl0 : 0 ≤ l := div_nonneg hv hV0.le
  have hl1 : l ≤ 1 := by rw [div_le_one hV0]; exact hvV
  have hqlam : q - C = (1 - l) * (1 - C) + l * (qs - C) := by
    simp only [hq, hqs, hl]; field_simp; ring
  have hconv := sr2Ed_inv_convex (a := 1 - C) (b := qs - C) (l := l) (by linarith) (by linarith)
    hl0 hl1
  rw [← hqlam] at hconv
  have hKc := mul_le_mul_of_nonneg_left hconv hK0
  -- endpoint values
  set xA := e + C * (e - (-H0 + D)) / (1 - C) with hxA
  have hφ1 : xA ≤ 1 + C - A - K / (1 - C) := by
    have hds' := h.dst_le
    have h1C : 1 - C ≠ 0 := by linarith
    have : 1 + C - A - K / (1 - C) - xA = C * (D - dst) / (1 - C) := by
      simp only [hxA, hA, hK]; field_simp; ring
    have : 0 ≤ C * (D - dst) / (1 - C) := div_nonneg (by nlinarith) (by linarith)
    linarith
  have hφs : 0 ≤ qs + C - A - K / (qs - C) := by
    have hqsC : 0 < qs - C := by linarith
    have hfix := h.hfix
    rw [← hqs] at hfix
    have hqs0 : 0 < qs := by linarith
    have e1 : qs + C - A - K / (qs - C) = (qs ^ 2 - A * qs + C * H0) / (qs - C) := by
      field_simp; ring
    rw [e1]
    apply div_nonneg _ hqsC.le
    have : 1 - qs ≤ e + C * (H0 / qs - dst) := by rw [hqs]; ring_nf; ring_nf at hfix; linarith
    have h2 := mul_le_mul_of_nonneg_right this hqs0.le
    have h3 : C * (H0 / qs - dst) * qs = C * H0 - C * dst * qs := by field_simp
    nlinarith [h2, h3]
  have hxlow : (1 - l) * xA ≤ x := by
    have hqlin : q = (1 - l) * 1 + l * qs := by
      simp only [hq, hqs, hl]; field_simp; ring
    have : q + C - A - K * (1 / (q - C)) ≥
        (1 - l) * (1 + C - A - K / (1 - C)) + l * (qs + C - A - K / (qs - C)) := by
      have e4 : (1 - l) * (1 + C - A - K / (1 - C)) + l * (qs + C - A - K / (qs - C)) =
          ((1 - l) * 1 + l * qs) + C - A - K * ((1 - l) / (1 - C) + l / (qs - C)) := by ring
      rw [e4, ← hqlin]; linarith [hKc]
    have hKq : K * (1 / (q - C)) = K / (q - C) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hφ1 (by linarith : (0:ℝ) ≤ 1 - l),
      mul_nonneg hl0 hφs]
  have hxA0 : 0 ≤ xA := by
    have : 0 ≤ C * (e - (-H0 + D)) / (1 - C) := div_nonneg (by nlinarith [h.hT1]) (by linarith)
    linarith [h.he]
  have t1 : 1 ≤ sr2Phi3 s t W e 0 0 xA := by
    unfold sr2Phi3; rw [h.F0 0, h.F0 1]; simpa using h.tA
  have t2 : 1 ≤ sr2Phi3 s t W e 0 V 0 := by
    unfold sr2Phi3; rw [h.F0 0, h.F0 2]; simpa using h.tV
  refine sr2Phi3_seg h.he h.ht0 h.hW le_rfl le_rfl hxA0 le_rfl hV0.le le_rfl
    (by linarith : (0:ℝ) ≤ 1 - l) (by linarith) t1 t2 (by simp) ?_ (by linarith)
  have : (1 - (1 - l)) * V = v := by simp only [hl]; field_simp; ring
  linarith

end

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

set_option maxHeartbeats 3200000 in
/-- **Face `x = 0`** (`edges.md`, bullets two to four). -/
theorem Sr2EdHyp.faceX (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y v 0) (hvV : v ≤ V) : 1 ≤ sr2Phi3 s t W e y v 0 := by
  obtain ⟨hy, hv, -, hv1, hY, hF, hP⟩ := hf
  have hC0 := h.hC0; have hC1 := h.hC1; have hH0 := h.hH0; have hqC := h.hqC
  have he := h.he
  set p := (H0 - D * (1 - e)) / (1 + D) with hp
  obtain ⟨hp0, hpe⟩ := h.pdef_pos
  have hb0 := h.b0_pos
  have hb0H := h.b0_le
  -- the old tests as points
  have tP3 : 1 ≤ sr2Phi3 s t W e p (e - p) 0 := by
    unfold sr2Phi3; rw [h.F0 2]; simpa using h.tP
  have tE3 : 1 ≤ sr2Phi3 s t W e e 0 0 := by
    unfold sr2Phi3; rw [h.F0 1, h.F0 2, sr2F_e _ _ _ he (h.ht 0) (h.hs 0).le]
    linarith [h.tB]
  have tV3 : 1 ≤ sr2Phi3 s t W e 0 V 0 := by
    unfold sr2Phi3; rw [h.F0 0, h.F0 2]; simpa using h.tV
  have tv03 : 1 ≤ sr2Phi3 s t W e b0 v0 0 := by
    unfold sr2Phi3; rw [h.F0 2]; simpa using h.tv0
  have hV0 : 0 < V := he.trans h.hV
  by_cases hyp : p ≤ y
  · -- `y ≥ p`: the mixed test at `p` and the `y`-axis test
    by_cases hye : e ≤ y
    · exact tE3.trans (sr2Phi3_mono he h.ht0 h.hW he.le le_rfl le_rfl hye hv le_rfl)
    · push Not at hye
      set θ := (e - y) / (e - p)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      refine sr2Phi3_seg he h.ht0 h.hW hp0.le (by linarith) le_rfl he.le le_rfl le_rfl hθ0 hθ1
        tP3 tE3 ?_ ?_ (by simp)
      · have : θ * (e - p) = e - y := div_mul_cancel₀ _ (by linarith)
        nlinarith
      · have : θ * (e - p) = e - y := div_mul_cancel₀ _ (by linarith)
        nlinarith
  push Not at hyp
  set qs := 1 - V with hqs
  set q := 1 - v with hq
  have hqq : qs ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hqs0 : 0 < qs := by linarith
  by_cases hyb : y ≤ b0
  · -- `0 ≤ y ≤ b₀`: `v ≥ V − y k`
    have hu : 0 ≤ (0 - y + H0) / q := div_nonneg (by linarith) hq0.le
    have hds := h.dstar hu hF hP
    set k := (1 + C / qs) / (1 - C * H0 / qs ^ 2) with hk
    have hden : 0 < 1 - C * H0 / qs ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; exact h.hqH
    have hvk : V - y * k ≤ v := by
      -- `H₀/q ≥ H₀/q_* + H₀ (v − V)/q_*²` and `y/q ≤ y/q_*`
      have i1 : H0 / qs + H0 * (v - V) / qs ^ 2 ≤ H0 / q := by
        rw [div_add_div _ _ hqs0.ne' (by positivity), div_le_div_iff₀ (by positivity) hq0]
        have : v - V = qs - q := by simp only [hq, hqs]; ring
        rw [this]
        nlinarith [mul_nonneg hH0.le (sq_nonneg (q - qs)), hqs0, hq0]
      have i2 : y / q ≤ y / qs := div_le_div_of_nonneg_left hy hqs0 hqq
      have hfix := h.hfix
      rw [← hqs] at hfix
      have hlin : C * (H0 / qs + H0 * (v - V) / qs ^ 2 - y / qs - dst) ≤ y + v - e := by
        have : (0 - y + H0) / q = H0 / q - y / q := by ring
        rw [this] at hds
        nlinarith [mul_le_mul_of_nonneg_left i1 hC0.le, mul_le_mul_of_nonneg_left i2 hC0.le]
      -- rearrange
      have e1 : C * (H0 / qs + H0 * (v - V) / qs ^ 2 - y / qs - dst) =
          C * (H0 / qs - dst) + (v - V) * (C * H0 / qs ^ 2) - y * (C / qs) := by ring
      rw [e1] at hlin
      have hm : (v - V) * (1 - C * H0 / qs ^ 2) ≥ -(y * (1 + C / qs)) := by nlinarith
      have : y * k * (1 - C * H0 / qs ^ 2) = y * (1 + C / qs) := by
        rw [hk, mul_assoc, div_mul_cancel₀ _ hden.ne']
      nlinarith
    set θ := 1 - y / b0
    have hθ0 : 0 ≤ θ := by
      simp only [θ]; rw [sub_nonneg, div_le_one hb0]; exact hyb
    have hθ1 : θ ≤ 1 := by simp only [θ]; linarith [div_nonneg hy hb0.le]
    refine sr2Phi3_seg he h.ht0 h.hW le_rfl hV0.le le_rfl hb0.le h.hv00.le le_rfl hθ0 hθ1
      tV3 tv03 ?_ ?_ (by simp)
    · have : (1 - θ) * b0 = y := by simp only [θ]; field_simp; ring
      linarith
    · -- `θ V + (1 − θ) v₀ ≤ V − y k ≤ v`
      have hv0 : v0 ≤ V - b0 * k := by
        have := h.hv0
        rw [← hqs] at this
        simp only [hk]; rw [← mul_div_assoc]; exact this
      have : (1 - θ) = y / b0 := by simp only [θ]; ring
      rw [this]
      have h2 : y / b0 * (V - v0) ≥ y * k := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hb0]
        nlinarith [mul_le_mul_of_nonneg_left hv0 hy]
      nlinarith
  · -- `b₀ < y < p`: only in the split case, `u ≤ 0`
    push Not at hyb
    rcases h.hsplit with ⟨hd, hCc, hU1, hDd, hds, hb, hv0s⟩ | ⟨-, hb, -⟩
    swap
    · exfalso; rw [hb] at hyb; linarith
    have hu : (0 - y + H0) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
    have hFu : sr2PlF U α ((0 - y + H0) / q) = U * ((0 - y + H0) / q) := by
      unfold sr2PlF; exact if_pos hu
    rw [hFu] at hF
    have hcd : 0 < 1 - c * d := by nlinarith [h.hc]
    -- `Y ≥ q Y ≥ c (U (H₀ − y) − d q)`
    have hlin : c * (U * (H0 - y) - d * q) ≤ y + v - e := by
      have h1 : q * (y + v - e) ≤ y + v - e := by
        have : q ≤ 1 := by linarith
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hF hq0.le
      have h3 : q * (c * (U * ((0 - y + H0) / q) - d)) = c * (U * (H0 - y) - d * q) := by
        field_simp; ring
      linarith
    -- `v ≥ ℓ(y)` with `ℓ` affine, `ℓ(b₀) ≥ v₀`, `ℓ(p) = e − p`
    set ℓ : ℝ → ℝ := fun z => (e - z + c * U * (H0 - z) - c * d) / (1 - c * d)
    have hvl : ℓ y ≤ v := by
      simp only [ℓ]; rw [div_le_iff₀ hcd]
      simp only [hq] at hlin; nlinarith
    have hlb : v0 ≤ ℓ b0 := by
      simp only [ℓ]; rw [hb]
      have : c * U * (H0 - H0) = 0 := by ring
      rw [this, add_zero]; exact hv0s
    have hlp : ℓ p = e - p := by
      simp only [ℓ]
      rw [div_eq_iff hcd.ne']
      have hUD : U * D = d := by rw [hDd]; field_simp [h.hU.ne']
      have hpD : p * (1 + D) = H0 - D * (1 - e) := by
        simp only [hp]; exact div_mul_cancel₀ _ (by linarith [h.hD0])
      have : U * (H0 - p) = d * (1 - e + p) := by
        have : H0 - p = D * (p + 1 - e) := by linarith
        rw [this, ← hUD]; ring
      nlinarith
    set θ := (p - y) / (p - b0)
    have hpb : 0 < p - b0 := by linarith
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpb.le
    have hθ1 : θ ≤ 1 := by rw [div_le_one hpb]; linarith
    have hyθ : θ * b0 + (1 - θ) * p = y := by simp only [θ]; field_simp; ring
    have hlaff : ℓ y = θ * ℓ b0 + (1 - θ) * ℓ p := by
      rw [← hyθ]; simp only [ℓ]; field_simp; ring
    refine sr2Phi3_seg he h.ht0 h.hW hb0.le h.hv00.le le_rfl hp0.le (by linarith) le_rfl hθ0 hθ1
      tv03 tP3 (le_of_eq hyθ) ?_ (by simp)
    rw [hlaff] at hvl
    nlinarith [mul_le_mul_of_nonneg_left hlb hθ0, hlp]

end

/-- Exit times of a point of a bounded interval `{v' | ∀ j, 0 ≤ a_j + b_j v'}`. -/
theorem sr2Ed_exit {m : ℕ} (a b : Fin m → ℝ) (v : ℝ) (hv : ∀ j, 0 ≤ a j + b j * v)
    (hp : ∃ j, 0 < b j) (hn : ∃ j, b j < 0) :
    ∃ lo hi : ℝ, lo ≤ v ∧ v ≤ hi ∧ (∀ j, 0 ≤ a j + b j * lo) ∧ (∀ j, 0 ≤ a j + b j * hi) ∧
      (∃ j, a j + b j * lo = 0) ∧ (∃ j, a j + b j * hi = 0) := by
  set Sn := Finset.univ.filter (fun j => b j < 0)
  set Sp := Finset.univ.filter (fun j => 0 < b j)
  have hSn : Sn.Nonempty := by obtain ⟨j, hj⟩ := hn; exact ⟨j, by simp [Sn, hj]⟩
  have hSp : Sp.Nonempty := by obtain ⟨j, hj⟩ := hp; exact ⟨j, by simp [Sp, hj]⟩
  obtain ⟨jn, hjn, hneq⟩ := Finset.exists_mem_eq_inf' hSn (fun j => (a j + b j * v) / (-b j))
  obtain ⟨jp, hjp, hpeq⟩ := Finset.exists_mem_eq_inf' hSp (fun j => (a j + b j * v) / b j)
  set δn := Sn.inf' hSn (fun j => (a j + b j * v) / (-b j))
  set δp := Sp.inf' hSp (fun j => (a j + b j * v) / b j)
  have hbn : b jn < 0 := by simpa [Sn] using hjn
  have hbp : 0 < b jp := by simpa [Sp] using hjp
  have hδn : 0 ≤ δn := by rw [hneq]; exact div_nonneg (hv jn) (by linarith)
  have hδp : 0 ≤ δp := by rw [hpeq]; exact div_nonneg (hv jp) hbp.le
  refine ⟨v - δp, v + δn, by linarith, by linarith, fun j => ?_, fun j => ?_, ⟨jp, ?_⟩, ⟨jn, ?_⟩⟩
  · rcases le_or_gt (b j) 0 with h | h
    · nlinarith [hv j]
    · have hle : δp ≤ (a j + b j * v) / b j := Finset.inf'_le _ (by simp [Sp, h])
      rw [le_div_iff₀ h] at hle; nlinarith
  · rcases le_or_gt 0 (b j) with h | h
    · nlinarith [hv j]
    · have hle : δn ≤ (a j + b j * v) / (-b j) := Finset.inf'_le _ (by simp [Sn, h])
      rw [le_div_iff₀ (by linarith)] at hle; nlinarith
  · rw [hpeq]; have := hbp.ne'; field_simp; ring
  · rw [hneq]; have := hbn.ne; field_simp; ring

section
variable {s t W : Fin 3 → ℝ} {e c C D U α d H0 dst b0 V v0 : ℝ}

/-- Points with the same `u` and enough excess are contacts. -/
private theorem sr2Ed_feas_of {u y v x : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) (hx : 0 ≤ x) (hv1 : v < 1)
    (hu : x - y + H0 = u * (1 - v))
    (hg : max 0 (max (c * (sr2PlF U α u - d)) (C * (u - D))) ≤ x + y + v - e) :
    Sr2EdFeas e c C D U α d H0 y v x := by
  have hq : (x - y + H0) / (1 - v) = u := by rw [hu]; field_simp [show (1 - v) ≠ 0 by linarith]
  refine ⟨hy, hv, hx, hv1, ?_, ?_, ?_⟩ <;> (try rw [hq]) <;>
    linarith [le_max_left (0:ℝ) (max (c * (sr2PlF U α u - d)) (C * (u - D))),
      le_max_right (0:ℝ) (max (c * (sr2PlF U α u - d)) (C * (u - D))),
      le_max_left (c * (sr2PlF U α u - d)) (C * (u - D)),
      le_max_right (c * (sr2PlF U α u - d)) (C * (u - D))]

/-- A contact on one of the faces `x = 0`, `y = 0`, `v = 0` (with `v ≤ V`) or with `v ≥ V`. -/
private theorem Sr2EdHyp.faces (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y v x)
    (hface : x = 0 ∨ y = 0 ∨ v = 0 ∨ V ≤ v) : 1 ≤ sr2Phi3 s t W e y v x := by
  rcases le_or_gt V v with hV | hV
  · exact h.faceV hf.1 hf.2.2.1 hV
  rcases hface with h0 | h0 | h0 | h0
  · subst h0; exact h.faceX hf hV.le
  · subst h0; exact h.faceY hf hV.le
  · subst h0; exact h.face0 hf
  · exact absurd h0 (not_le.mpr hV)

set_option maxHeartbeats 3200000 in
/-- **The three-face argument** (`edges.md`): every contact satisfies (7). -/
theorem Sr2EdHyp.main (h : Sr2EdHyp s t W e c C D U α d H0 dst b0 V v0) {y v x : ℝ}
    (hf : Sr2EdFeas e c C D U α d H0 y v x) : 1 ≤ sr2Phi3 s t W e y v x := by
  rcases le_or_gt V v with hV | hV
  · exact h.faceV hf.1 hf.2.2.1 hV
  obtain ⟨hy, hv, hx, hv1, hY, hF, hP⟩ := hf
  have he := h.he
  have hVl := h.V_lt
  set q := 1 - v with hq
  have hq0 : 0 < q := by linarith
  set u := (x - y + H0) / q with hu
  have hwu : x - y = u * q - H0 := by simp only [hu]; field_simp; ring
  set g := max 0 (max (c * (sr2PlF U α u - d)) (C * (u - D))) with hg
  have hYg : g ≤ x + y + v - e := max_le hY (max_le hF hP)
  have hg0 : 0 ≤ g := le_max_left _ _
  -- reduce `σ = x + y` at fixed `v`
  set w := u * q - H0 with hw
  set σ1 := max |w| (e - v + g) with hσ1
  set x1 := (σ1 + w) / 2
  set y1 := (σ1 - w) / 2
  have hσ1a : |w| ≤ σ1 := le_max_left _ _
  have hσ1b : e - v + g ≤ σ1 := le_max_right _ _
  have hσ1le : σ1 ≤ x + y := by
    apply max_le
    · rw [abs_le]; constructor <;> linarith
    · linarith
  have hx1 : 0 ≤ x1 := by simp only [x1]; linarith [neg_abs_le w]
  have hy1 : 0 ≤ y1 := by simp only [y1]; linarith [le_abs_self w]
  have hx1x : x1 ≤ x := by simp only [x1]; linarith
  have hy1y : y1 ≤ y := by simp only [y1]; linarith
  have hdom := sr2Phi3_mono (s := s) (t := t) (W := W) he h.ht0 h.hW hy1 hv hx1 hy1y le_rfl hx1x
  refine le_trans ?_ hdom
  have hf1 : Sr2EdFeas e c C D U α d H0 y1 v x1 :=
    sr2Ed_feas_of (u := u) hy1 hv hx1 hv1 (by simp only [x1, y1, hw, hq]; ring)
      (show g ≤ x1 + y1 + v - e by simp only [x1, y1]; linarith)
  rcases le_or_gt (e - v + g) |w| with hcase | hcase
  · -- `σ₁ = |w|`: on `x = 0` or `y = 0`
    have hσ : σ1 = |w| := max_eq_left hcase
    apply h.faces hf1
    rcases le_total 0 w with hw0 | hw0
    · right; left; simp only [y1]; rw [hσ, abs_of_nonneg hw0]; ring
    · left; simp only [x1]; rw [hσ, abs_of_nonpos hw0]; ring
  · -- slide along `σ' = e − v' + g`
    have hσ : σ1 = e - v + g := max_eq_right hcase.le
    set A4 : Fin 4 → ℝ := ![(e + g + u - H0) / 2, (e + g - u + H0) / 2, 0, V]
    set B4 : Fin 4 → ℝ := ![-(1 + u) / 2, -(1 - u) / 2, 1, -1]
    have hxv : ∀ v' : ℝ, A4 0 + B4 0 * v' = ((e - v' + g) + (u * (1 - v') - H0)) / 2 := by
      intro v'; simp [A4, B4]; ring
    have hyv : ∀ v' : ℝ, A4 1 + B4 1 * v' = ((e - v' + g) - (u * (1 - v') - H0)) / 2 := by
      intro v'; simp [A4, B4]; ring
    have hvv : ∀ v' : ℝ, A4 2 + B4 2 * v' = v' := by intro v'; simp [A4, B4]
    have hVv : ∀ v' : ℝ, A4 3 + B4 3 * v' = V - v' := by intro v'; simp [A4, B4]; ring
    have hall : ∀ j, 0 ≤ A4 j + B4 j * v := by
      intro j; fin_cases j
      · show 0 ≤ A4 0 + B4 0 * v; rw [hxv]; have : x1 = _ := rfl; simp only [x1, hσ, hw] at this
        linarith [hx1, show x1 = ((e - v + g) + (u * (1 - v) - H0)) / 2 by simp only [x1, hσ, hw, hq]]
      · show 0 ≤ A4 1 + B4 1 * v; rw [hyv]
        linarith [hy1, show y1 = ((e - v + g) - (u * (1 - v) - H0)) / 2 by simp only [y1, hσ, hw, hq]]
      · show 0 ≤ A4 2 + B4 2 * v; rw [hvv]; exact hv
      · show 0 ≤ A4 3 + B4 3 * v; rw [hVv]; linarith
    obtain ⟨lo, hi, hlo, hhi, hlo_ok, hhi_ok, ⟨jl, hjl⟩, ⟨jh, hjh⟩⟩ :=
      sr2Ed_exit A4 B4 v hall ⟨2, by simp [B4]⟩ ⟨3, by simp [B4]⟩
    -- the point at a parameter `v'` of the slide
    have endpoint : ∀ v' : ℝ, (∀ j, 0 ≤ A4 j + B4 j * v') → (∃ j, A4 j + B4 j * v' = 0) →
        1 ≤ sr2Phi3 s t W e (((e - v' + g) - (u * (1 - v') - H0)) / 2) v'
          (((e - v' + g) + (u * (1 - v') - H0)) / 2) := by
      intro v' hok htight
      have h0 := hok 0; have h1 := hok 1; have h2 := hok 2; have h3 := hok 3
      rw [hxv] at h0; rw [hyv] at h1; rw [hvv] at h2; rw [hVv] at h3
      have hfe : Sr2EdFeas e c C D U α d H0 (((e - v' + g) - (u * (1 - v') - H0)) / 2) v'
          (((e - v' + g) + (u * (1 - v') - H0)) / 2) :=
        sr2Ed_feas_of (u := u) h1 h2 h0 (by linarith) (by ring) (by linarith)
      apply h.faces hfe
      obtain ⟨j, hj⟩ := htight
      fin_cases j
      · left; have hj' : A4 0 + B4 0 * v' = 0 := hj
        rw [hxv] at hj'; exact hj'
      · right; left; have hj' : A4 1 + B4 1 * v' = 0 := hj
        rw [hyv] at hj'; exact hj'
      · right; right; left; have hj' : A4 2 + B4 2 * v' = 0 := hj
        rw [hvv] at hj'; exact hj'
      · right; right; right; have hj' : A4 3 + B4 3 * v' = 0 := hj
        rw [hVv] at hj'; linarith
    have e1 := endpoint lo hlo_ok ⟨jl, hjl⟩
    have e2 := endpoint hi hhi_ok ⟨jh, hjh⟩
    have hx1e : x1 = ((e - v + g) + (u * (1 - v) - H0)) / 2 := by simp only [x1, hσ, hw, hq]
    have hy1e : y1 = ((e - v + g) - (u * (1 - v) - H0)) / 2 := by simp only [y1, hσ, hw, hq]
    rw [hx1e, hy1e]
    rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
    · have : v = lo := le_antisymm (heq ▸ hhi) hlo
      rw [this]; exact e1
    · set θ := (hi - v) / (hi - lo)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hvθ : θ * lo + (1 - θ) * hi = v := by simp only [θ]; field_simp; ring
      have hok_lo := hlo_ok; have hok_hi := hhi_ok
      have l0 := hok_lo 0; have l1 := hok_lo 1; have l2 := hok_lo 2
      have r0 := hok_hi 0; have r1 := hok_hi 1; have r2 := hok_hi 2
      rw [hxv] at l0 r0; rw [hyv] at l1 r1; rw [hvv] at l2 r2
      refine sr2Phi3_seg he h.ht0 h.hW l1 l2 l0 r1 r2 r0 hθ0 hθ1 e1 e2 ?_ ?_ ?_
      · rw [← hvθ]; ring_nf; exact le_rfl
      · rw [hvθ]
      · rw [← hvθ]; ring_nf; exact le_rfl

end

end Sr2Edges

end Modular
end APSPResearch
