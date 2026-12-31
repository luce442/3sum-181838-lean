/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound3 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound6
set_option maxHeartbeats 1800000

/-!
# STATUS (the cap checker, cap soundness in real geometry) — read this first

All files in this group build with `lake build`. They contain no sorry, axiom or native_decide, and the axioms
are only propext, Classical.choice and Quot.sound. The chain is
`ModSr2CapSound4 → 5 → 6 → 3`, with `ModSr2Edges` (imports 5) and `ModSr2CapDualSound`
(imports ModSr2CapMove and 6).

**Proved (real geometry, cap.md / edges.md).**
* §4 (5): `sr2Ang_arcsin_ge`, `sr2Ang_lower`, `sr2Ang_bounds` (CapSound4).
* §5 (6): `sr2PlF`, `sr2Pl_case` (two threshold cases), `sr2Pl_plane` (tangent plane) (CapSound4).
* §5 (7), the corner polyhedron (CapSound5):
  * `sr2Poly_simplex`, `sr2Poly_two_planes` (the vertex reduction);
  * `sr2Corner_axis`, `sr2Corner_mixed`;
  * `sr2Corner_basic`: (7) from the vertex tests of the `corners`, both B0 branches, plus and
    minus orientation via the index choice `a, b`.
* edges.md (Edges):
  * `Sr2EdHyp` collects the real hypotheses (minus, X' < 0, B0 < 0; split and non-split);
  * `Sr2EdFeas` is the contact predicate;
  * faces `faceV`, `face0`, `faceY`, `faceX`, then `sr2Ed_exit` and the three-face theorem
    `Sr2EdHyp.main`.
* §6 (CapSound6):
  * `sr2M`, `sr2b` (rows exactly as in `planes`);
  * `sr2Rows_of_retained'` derives (8) from the contact-era `sr_retained_side`;
  * `sr2Dual_core`;
  * `sr2Dual_direct` (constant multiplier, endpoint checks);
  * `sr2Dual_inter` (interpolated multipliers);
  * `sr2Tstar`, `sr2Tstar_convex`.
* §3 (this file): `sr2Sector_cover` (hull cover of one sector), `sr2Hull_lin`, `sr2Perp_minus`,
  `sr2Perp_plus`, `sr2Vminus_test`, `sr2Vplus_test`, `sr2Perp_zero` (IVT), `sr2Bound4_Q` and
  `sr2Bound4_z` (bound (4) and z² ≥ f).
* Interval bridge (CapDualSound): `sr2DS_planeRow` and `sr2DS_valid_sound`. From
  `planes … = some M` and `valid … = true` they give the hypotheses of `sr2Dual_direct` and
  `sr2Dual_inter` with u = v/unitZ.

**Remaining, in order.**
1. Interval soundness of the rest of the Move/Check. Each item should yield the real
   hypotheses of the lemmas above.
   * `dual`: weights and cost at `lo`/`hi`, giving `sr2Dual_direct`/`_inter` with
     `N(v) = B + ε u(v) pd + v hd`.
   * `corners`, `cornerAxis`, `cornerEdge`, `cornerF`: give `sr2Corner_basic` hypotheses
     (plus case, and minus case with X ≥ 0).
   * `cornerEdges` / `edgeIter`: give `Sr2EdHyp`. The iterates must be checked: `V_k < 1`
     follows from `div` success, and `hfix` holds because the iteration is increasing once
     `V_6 > e`; the guards checked by the code are hqC, hqH and hguard.
   * `tangentLine`: gives the `sr2Pl_plane` hypotheses. Take A = lower(1+3αh²) and
     B = upper(2αh³). The search loop only needs h ≥ 0.
   * `angles`: gives `c ≤ √f·b`, `ratio ≥ factor/b`, with b from `sr2Ang_bounds`
     (I ≥ lower r, π < 22/7).
   * `horizontal`: gives f through `sr2Bound4_Q`/`_z`. Each vertex ratio is maximized at the
     interval ends by `sr2Ratio_le_max`. Use `sr2Hull_lin` for the hull points.
   * `mkPath`: gives the `v±` tests (`sr2Vminus_test`/`sr2Vplus_test`), positivity of N and u
     on [left, right], and `setAngles` (m* = min(s0,s2) − .724, I).
   * `tangent`: covers the cone recentering δ and the scaling x_i ↦ x_i/w_i.
   * `region`: gives the vertices `sr2V (j/n) (cut_j/1000)` for `sr2Sector_cover`.
   * `boosted`: radial credit. Uses `sr2Rad_*` in ModSr2Radial.
   Consume the `BoxSem`/`boxAt_sound` from ModSr2CapFormsSound, and `walkP` with
   `GroupCertified` (the cap checker recommends stating over `walkP`, not the Bool `walk`).
2. The geometric composition (CapSound2), modeled on ModSrContactBridge
   `sr_contact_cell_from_secondBary` / `sr_contact_cell_exists`.
   * Identities (1)–(3) (contact-era srV, sr_zeroSum_radSq, sr_secondBary_*).
   * The IVT zero along the barycenter path (`sr_barycenter_continuousOn` + `sr2Perp_zero`).
   * The radial split, ζ via the cap checker `sr2Hemi_zeta_routes`, then (5), (6) and (7) (`Sr2EdHyp.main`
     or `sr2Corner_basic`), then (8) (`sr_retained_side` + `sr2Rows_of_retained'`) and the dual
     (`sr2Dual_*`).
   * Final statement: `walkP gs (GroupCertified st) Cone3.root skel pending 0` ⇒ no price
     violation on the tree's triangle.

**the cap checker interface freeze.** the cap checker has frozen the signatures and semantics of all of
ModSr2CapForms/Move/Check/FormsSound (corners, cornerEdges, dual, mkPath, horizontal, tangent,
tangentLine, angles, boosted, region, edgeIter, checkGroup, walkP).

**the cap checker export shape (agreed).** ModSr2CapCertHd (namespace Sr2Cap) defines
`CapTreeCert ax st s0 s1 s2 gs skel` := `formsOK … = true ∧ groupsWF gs = true ∧
(∃ bs, gs = attachB (formGroups ax s0 s1 s2) bs) ∧ cuts-ok ∧
walkP gs (GroupCertified st) Cone3.root skel (range (n−1), range (n−1)) 0`, with one
`cdT_cert` per tree in ModSr2CapCertT. The final theorem should be generic:
`CapTreeCert ax st s0 s1 s2 gs skel → no price violation for ax, scales s, settings st`.

**Pitfalls.**
* Do not use `let` in statements; heavy `set` contexts make nlinarith time out.
* `field_simp` needs `≠ 0` facts in context.
* `fin_cases` produces `A ⟨0, _⟩` forms. Restate a hypothesis with `have h' : A 0 + … := h`
  before rewriting it.
* Implicit real parameters determined only by a `by ring` argument must be passed explicitly.
* `push_neg` is deprecated; use `push Not`.
* The Lean MCP tools cannot switch to this project; use pqc.sh.
-/

/-!
# the cap checker §3: hull cover, the interval `[v₋, v₊]` and bound (4) (ModSr2CapSound3)

Reference: `cap.md` §3.

* `sr2Sector_cover`: in a sector `t ∈ [t_j, t_k]` of the simplex (ratio of the last two
  coordinates) a point lies in the hull of the two cut points and the two edge points, or in
  the hull of the two cut points and the axis point (stated for linear functionals).
* `sr2Hull_lin`: a linear functional bounded at the vertices of a convex combination.
* `sr2Perp_minus` / `sr2Perp_plus`: the perpendicular projection `hv − h_vec·(L − K)` is `≤ 0`
  at `v ≤ v₋` and `≥ 0` at `v ≥ v₊` (vertex form of the endpoint tests).
* `sr2Perp_zero`: the intermediate zero (continuity, IVT).
* `sr2Bound4_Q`, `sr2Bound4_z`: bound (4), `ε P_{P*}/(G b*) ≥ uR − F` and `z² ≥ f`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Hull

/-- The simplex point with first coordinate `p` and ratio `t` of the last two coordinates. -/
def sr2V (t p : ℝ) : Fin 3 → ℝ := ![p, (1 - p) * t, (1 - p) * (1 - t)]

/-- The linear functional `a·x`. -/
def sr2Dot (a x : Fin 3 → ℝ) : ℝ := a 0 * x 0 + a 1 * x 1 + a 2 * x 2

theorem sr2Dot_V (a : Fin 3 → ℝ) (t p : ℝ) :
    sr2Dot a (sr2V t p) = a 0 * p + a 1 * ((1 - p) * t) + a 2 * ((1 - p) * (1 - t)) := by
  simp [sr2Dot, sr2V]

/-- Two-point convex combination bound. -/
private theorem sr2_cc {x y c θ : ℝ} (hx : x ≤ c) (hy : y ≤ c) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ * x + (1 - θ) * y ≤ c := by nlinarith

set_option maxHeartbeats 1600000 in
/-- **Hull cover of one sector** (cap.md §3, "For each fixed ratio the segment between the axis
point and the opposite edge meets the segment joining the two cut points"). -/
theorem sr2Sector_cover {tj tk cj ck t l0 : ℝ} (htj : tj < tk) (hcj0 : 0 ≤ cj) (hcj1 : cj < 1)
    (hck0 : 0 ≤ ck) (hck1 : ck < 1) (ht0 : tj ≤ t) (ht1 : t ≤ tk) (hl0 : 0 ≤ l0) (hl1 : l0 ≤ 1) :
    (∀ (a : Fin 3 → ℝ) (c : ℝ), sr2Dot a (sr2V tj cj) ≤ c → sr2Dot a (sr2V tk ck) ≤ c →
        sr2Dot a (sr2V tj 0) ≤ c → sr2Dot a (sr2V tk 0) ≤ c → sr2Dot a (sr2V t l0) ≤ c) ∨
    (∀ (a : Fin 3 → ℝ) (c : ℝ), sr2Dot a (sr2V tj cj) ≤ c → sr2Dot a (sr2V tk ck) ≤ c →
        sr2Dot a ![1, 0, 0] ≤ c → sr2Dot a (sr2V t l0) ≤ c) := by
  -- the crossing point `Q = ν V(t_j, c_j) + (1 − ν) V(t_k, c_k)` has ratio `t`
  set α := (1 - cj) * (t - tj)
  set β := (1 - ck) * (tk - t)
  have hα : 0 ≤ α := mul_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ β := mul_nonneg (by linarith) (by linarith)
  have hαβ : 0 < α + β := by
    rcases eq_or_lt_of_le hα with h | h
    · have : t = tj ∨ cj = 1 := by
        rcases mul_eq_zero.mp h.symm with h' | h'
        · right; linarith
        · left; linarith
      rcases this with h' | h'
      · simp only [β, h']; nlinarith
      · exact absurd h' hcj1.ne
    · linarith
  set ν := β / (α + β)
  have hν0 : 0 ≤ ν := div_nonneg hβ hαβ.le
  have hν1 : ν ≤ 1 := by rw [div_le_one hαβ]; linarith
  set q0 := ν * cj + (1 - ν) * ck
  have hq0 : 0 ≤ q0 := by positivity
  have hq1 : q0 < 1 := by
    have : q0 ≤ max cj ck := by
      have := le_max_left cj ck; have := le_max_right cj ck; nlinarith
    exact this.trans_lt (max_lt hcj1 hck1)
  -- the ratio condition `ν(1−c_j)(t_j − t) + (1−ν)(1−c_k)(t_k − t) = 0`
  have hrat : ν * (1 - cj) * (tj - t) + (1 - ν) * (1 - ck) * (tk - t) = 0 := by
    have h1ν : 1 - ν = α / (α + β) := by simp only [ν]; field_simp; ring
    rw [h1ν]; simp only [ν, α, β]; field_simp; ring
  -- `a·Q` as a combination
  have hQ : ∀ a : Fin 3 → ℝ, ν * sr2Dot a (sr2V tj cj) + (1 - ν) * sr2Dot a (sr2V tk ck) =
      q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t)) := by
    intro a; simp only [sr2Dot_V, q0]
    have : ν * (1 - cj) * tj + (1 - ν) * (1 - ck) * tk =
        (ν * (1 - cj) + (1 - ν) * (1 - ck)) * t := by linarith
    linear_combination (a 1 - a 2) * this
  -- the edge point `V(t, 0)` as a combination
  set μ := (tk - t) / (tk - tj)
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
  have hμ1 : μ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hE : ∀ a : Fin 3 → ℝ, μ * sr2Dot a (sr2V tj 0) + (1 - μ) * sr2Dot a (sr2V tk 0) =
      a 1 * t + a 2 * (1 - t) := by
    intro a; have : tk - tj ≠ 0 := by linarith
    simp only [sr2Dot_V, μ]; field_simp; ring
  have hL : ∀ a : Fin 3 → ℝ, sr2Dot a (sr2V t l0) = l0 * a 0 + (1 - l0) * (a 1 * t + a 2 * (1 - t)) := by
    intro a; rw [sr2Dot_V]; ring
  rcases le_total l0 q0 with hlq | hlq
  · left
    intro a c h1 h2 h3 h4
    have hQc : q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t)) ≤ c := by
      rw [← hQ]; exact sr2_cc h1 h2 hν0 hν1
    have hEc : a 1 * t + a 2 * (1 - t) ≤ c := by rw [← hE]; exact sr2_cc h3 h4 hμ0 hμ1
    rw [hL]
    rcases eq_or_lt_of_le hq0 with hq | hq
    · have : l0 = 0 := le_antisymm (hq ▸ hlq) hl0
      rw [this]; linarith
    · -- `ℓ = (l0/q0) Q + (1 − l0/q0) V(t,0)`
      set θ := l0 / q0
      have hθ0 : 0 ≤ θ := div_nonneg hl0 hq.le
      have hθ1 : θ ≤ 1 := by rw [div_le_one hq]; exact hlq
      have e : l0 * a 0 + (1 - l0) * (a 1 * t + a 2 * (1 - t)) =
          θ * (q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t))) +
          (1 - θ) * (a 1 * t + a 2 * (1 - t)) := by
        simp only [θ]; field_simp; ring
      rw [e]; exact sr2_cc hQc hEc hθ0 hθ1
  · right
    intro a c h1 h2 h3
    have hQc : q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t)) ≤ c := by
      rw [← hQ]; exact sr2_cc h1 h2 hν0 hν1
    have h3' : a 0 ≤ c := by simpa [sr2Dot] using h3
    rw [hL]
    -- `ℓ = θ E₀ + (1 − θ) Q` with `θ = (l0 − q0)/(1 − q0)`
    set θ := (l0 - q0) / (1 - q0)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have e : l0 * a 0 + (1 - l0) * (a 1 * t + a 2 * (1 - t)) =
        θ * a 0 + (1 - θ) * (q0 * a 0 + (1 - q0) * (a 1 * t + a 2 * (1 - t))) := by
      have : (1 - q0) ≠ 0 := by linarith
      simp only [θ]; field_simp; ring
    rw [e]; exact sr2_cc h3' hQc hθ0 hθ1

/-- A linear functional bounded at the vertices of a convex combination. -/
theorem sr2Hull_lin {m : ℕ} (pts : Fin m → Fin 3 → ℝ) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (a : Fin 3 → ℝ) (c : ℝ) (hv : ∀ j, sr2Dot a (pts j) ≤ c) :
    sr2Dot a (fun i => ∑ j, w j * pts j i) ≤ c := by
  have e : sr2Dot a (fun i => ∑ j, w j * pts j i) = ∑ j, w j * sr2Dot a (pts j) := by
    simp only [sr2Dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc ∑ j, w j * sr2Dot a (pts j) ≤ ∑ j, w j * c :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hw j)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

end Sr2Hull

section Sr2Perp

/-- `Λ q ≤ max(0, C q)`-type step: `hv + Λq ≤ 0` from the two ends `Λ = 0`, `Λ = C`. -/
theorem sr2Lam_affine {a q Λ C : ℝ} (h0 : a ≤ 0) (hC : a + C * q ≤ 0) (hΛ0 : 0 ≤ Λ)
    (hΛC : Λ ≤ C) : a + Λ * q ≤ 0 := by
  rcases le_total 0 q with hq | hq
  · nlinarith
  · nlinarith

/-- **The endpoint `v₋`** (cap.md §3). With `L = Λx`, `K ≥ 0`, `∑K ≤ Λ(A + vZ*)`, `h_i ≤ M`,
`M ≥ 0`, `0 ≤ Λ ≤ C`, `h ≥ 0` and the vertex test `hv + C(−T + M(A + vZ*)) ≤ 0` at `v ≤ 0`,
the projection `hv − h_vec·(L − K)` is `≤ 0`. -/
theorem sr2Perp_minus (hvec x K : Fin 3 → ℝ) (h v Λ C M A Z : ℝ) (hh : 0 ≤ h) (hv : v ≤ 0)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z)) (hM0 : 0 ≤ M)
    (hM : ∀ i, hvec i ≤ M) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ C)
    (htest : h * v + C * (-sr2Dot hvec x + M * (A + v * Z)) ≤ 0) :
    h * v - (sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K) ≤ 0 := by
  have hK' : sr2Dot hvec K ≤ M * (K 0 + K 1 + K 2) := by
    simp only [sr2Dot]
    nlinarith [mul_le_mul_of_nonneg_right (hM 0) (hK 0), mul_le_mul_of_nonneg_right (hM 1) (hK 1),
      mul_le_mul_of_nonneg_right (hM 2) (hK 2)]
  have hL : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have := sr2Lam_affine (a := h * v) (q := -sr2Dot hvec x + M * (A + v * Z)) (by nlinarith)
    htest hΛ0 hΛC
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left hKs hM0]

/-- **The endpoint `v₊`**: with `−h_i ≤ r`, `r ≥ 0` and the vertex test
`hv − C(T + r(A + vZ*)) ≥ 0` at `v ≥ 0`, the projection is `≥ 0`. -/
theorem sr2Perp_plus (hvec x K : Fin 3 → ℝ) (h v Λ C r A Z : ℝ) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z)) (hr0 : 0 ≤ r)
    (hr : ∀ i, -hvec i ≤ r) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ C)
    (htest : 0 ≤ h * v - C * (sr2Dot hvec x + r * (A + v * Z))) :
    0 ≤ h * v - (sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K) := by
  have hK' : -(r * (K 0 + K 1 + K 2)) ≤ sr2Dot hvec K := by
    simp only [sr2Dot]
    nlinarith [mul_le_mul_of_nonneg_right (hr 0) (hK 0), mul_le_mul_of_nonneg_right (hr 1) (hK 1),
      mul_le_mul_of_nonneg_right (hr 2) (hK 2)]
  have hL : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have := sr2Lam_affine (a := -(h * v)) (q := sr2Dot hvec x + r * (A + v * Z)) (by nlinarith)
    (by linarith) hΛ0 hΛC
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left hKs hr0]

/-- The vertex form of the `v₋` test: `v (h + CMZ*) ≤ C(T − MA)` with a positive denominator. -/
theorem sr2Vminus_test {h v C M A Z T : ℝ} (hd : 0 < h + C * M * Z)
    (hv : v ≤ C * (T - M * A) / (h + C * M * Z)) :
    h * v + C * (-T + M * (A + v * Z)) ≤ 0 := by
  rw [le_div_iff₀ hd] at hv; nlinarith

/-- The vertex form of the `v₊` test. -/
theorem sr2Vplus_test {h v C r A Z T : ℝ} (hd : 0 < h - C * r * Z)
    (hv : C * (T + r * A) / (h - C * r * Z) ≤ v) :
    0 ≤ h * v - C * (T + r * (A + v * Z)) := by
  rw [div_le_iff₀ hd] at hv; nlinarith

/-- **The intermediate zero** of a continuous projection with the endpoint signs. -/
theorem sr2Perp_zero {φ : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi) (hc : ContinuousOn φ (Set.Icc lo hi))
    (hlo : φ lo ≤ 0) (hhi : 0 ≤ φ hi) : ∃ v ∈ Set.Icc lo hi, φ v = 0 :=
  intermediate_value_Icc hle hc ⟨hlo, hhi⟩

/-- **Bound (4), first half** (cap.md §3): at the zero `h_vec·(L − K) = hv`, with
`Q = ε P_{P*}/(G b*) = uR − p·(L − K)`, `b₂ ≥ γh_i − p_i`, `b₂ ≥ 0`:
`Q ≥ uR − (C·max(0, U − γT + b₂(A + vZ*)) + γhv)`. -/
theorem sr2Bound4_Q (p hvec x K : Fin 3 → ℝ) (u R h v γ b2 Λ C A Z Q : ℝ)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z)) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ C)
    (hb2 : 0 ≤ b2) (hb2i : ∀ i, γ * hvec i - p i ≤ b2)
    (hzero : sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K = h * v)
    (hQ : Q = u * R - (sr2Dot p (fun i => Λ * x i) - sr2Dot p K)) :
    u * R - (C * max 0 (sr2Dot p x - γ * sr2Dot hvec x + b2 * (A + v * Z)) + γ * h * v) ≤ Q := by
  set w := sr2Dot p x - γ * sr2Dot hvec x + b2 * (A + v * Z)
  have hpK : -(b2 * (K 0 + K 1 + K 2)) ≤ sr2Dot p K - γ * sr2Dot hvec K := by
    simp only [sr2Dot]
    nlinarith [mul_le_mul_of_nonneg_right (hb2i 0) (hK 0), mul_le_mul_of_nonneg_right (hb2i 1) (hK 1),
      mul_le_mul_of_nonneg_right (hb2i 2) (hK 2)]
  have hLp : sr2Dot p (fun i => Λ * x i) = Λ * sr2Dot p x := by simp [sr2Dot]; ring
  have hLh : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have hΛw : Λ * w ≤ C * max 0 w := by
    rcases le_total 0 w with hw | hw
    · rw [max_eq_right hw]; nlinarith
    · rw [max_eq_left hw]; nlinarith
  rw [hLh] at hzero
  rw [hQ, hLp]
  have hz2 : γ * (Λ * sr2Dot hvec x) - γ * sr2Dot hvec K = γ * (h * v) := by
    rw [← hzero]; ring
  have hw : Λ * w = Λ * sr2Dot p x - γ * (Λ * sr2Dot hvec x) + b2 * (Λ * (A + v * Z)) := by
    simp only [w]; ring
  have hb := mul_le_mul_of_nonneg_left hKs hb2
  have : γ * h * v = γ * (h * v) := by ring
  linarith

/-- **Bound (4), second half**: `z² ≥ f` for `z = |P_{P*}|/(s₁|P|)`. -/
theorem sr2Bound4_z {pp Pn2 ε bs u G s1 R F f : ℝ} (hPn : 0 < Pn2) (hbs : 0 < bs) (hu : 0 < u)
    (hG : 0 < G) (hs1 : 0 < s1) (hε : ε = 1 ∨ ε = -1)
    (hP : Pn2 ≤ bs * (ε * u * pp)) (hQ : u * R - F ≤ ε * pp / (G * bs))
    (hf : f ≤ G / s1 ^ 2 * (R - F / u)) (hf0 : 0 < f) :
    f ≤ pp ^ 2 / (s1 ^ 2 * Pn2) := by
  have hεpp : bs * u * s1 ^ 2 * f ≤ ε * pp := by
    have h1 : G * bs * (u * R - F) ≤ ε * pp := by
      rw [le_div_iff₀ (by positivity)] at hQ; linarith
    have h2 : s1 ^ 2 * f ≤ G * (R - F / u) := by
      have : G / s1 ^ 2 * (R - F / u) * s1 ^ 2 = G * (R - F / u) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ s1 ^ 2)]
    have h3 : u * (R - F / u) = u * R - F := by field_simp
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ bs * u)
    calc bs * u * s1 ^ 2 * f = bs * u * (s1 ^ 2 * f) := by ring
      _ ≤ bs * u * (G * (R - F / u)) := this
      _ = G * bs * (u * (R - F / u)) := by ring
      _ = G * bs * (u * R - F) := by rw [h3]
      _ ≤ ε * pp := h1
  have hεpp0 : 0 < ε * pp := lt_of_lt_of_le (by positivity) hεpp
  have hsq : pp ^ 2 = (ε * pp) ^ 2 := by rcases hε with h | h <;> rw [h] <;> ring
  rw [le_div_iff₀ (by positivity), hsq]
  have : Pn2 * (s1 ^ 2 * f) ≤ bs * (ε * u * pp) * (s1 ^ 2 * f) :=
    mul_le_mul_of_nonneg_right hP (by positivity)
  nlinarith
end Sr2Perp

end Modular
end APSPResearch
