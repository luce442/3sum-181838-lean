/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapSound6 of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapSound5
import Submission.Egret.ModSrContactCorner
set_option maxHeartbeats 1800000

/-!
# the cap checker §6: the final three rows and the dual contradictions (ModSr2CapSound6)

Reference: `cap.md` §6.

* `sr2M`, `sr2b`: the matrix `M(N)` and right side `b(N)` of (8), rows cyclic `(k, k+1, k+2)`
  exactly as in the `planes`.
* `sr2Rows_of_retained`: (8) from the contact-era `sr_retained_side` (chord + (7)), one row per
  cyclic `k`.
* `sr2Dual_core`: a nonnegative multiplier with `uᵀM ≤ a` and `uᵀb > T` contradicts `My ≥ b`,
  `a·y ≤ T`, `y ≥ 0`.
* `sr2Dual_direct`: the direct choice `(N, w)`, constant multiplier, endpoint checks only
  (diagonal maxima of a linear-fractional function, affine `uᵀb(N)`, convex `T*`).
* `sr2Dual_inter`: the interchanged choice `(w, N)`, linearly interpolated multipliers.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2Rows

/-- The matrix `M(N)` of (8): row `k` with `(i, j) = (k+1, k+2)`. -/
noncomputable def sr2M (W N : Fin 3 → ℝ) (k c : Fin 3) : ℝ :=
  if c = k then max (2 - W (k + 1) - W (k + 2))
      (((W (k + 1) - W k) * N (k + 2) + (W (k + 2) - W k) * N (k + 1)) / N k)
  else if c = k + 1 then W (k + 2) - W (k + 1) else W (k + 1) - W (k + 2)

/-- The right side `b(N)` of (8). -/
def sr2b (W N : Fin 3 → ℝ) (k : Fin 3) : ℝ := W (k + 1) * N (k + 2) + W (k + 2) * N (k + 1)

theorem sr2M_row (W N Y : Fin 3 → ℝ) (k : Fin 3) :
    ∑ c, sr2M W N k c * Y c =
      max (2 - W (k + 1) - W (k + 2))
        (((W (k + 1) - W k) * N (k + 2) + (W (k + 2) - W k) * N (k + 1)) / N k) * Y k +
      (W (k + 1) - W (k + 2)) * (Y (k + 2) - Y (k + 1)) := by
  fin_cases k <;> simp [sr2M, Fin.sum_univ_three] <;> ring

/-- (8) from the retained-side chord bound of each cyclic row (`sr_retained_side`). -/
theorem sr2Rows_of_retained (W N Y : Fin 3 → ℝ) (G : ℝ)
    (h : ∀ k : Fin 3, G * (W (k + 1) * N (k + 2) + W (k + 2) * N (k + 1)) ≤
      max (2 - W (k + 1) - W (k + 2))
        (((W (k + 1) - W k) * N (k + 2) + (W (k + 2) - W k) * N (k + 1)) / N k) * Y k +
      (W (k + 1) - W (k + 2)) * (Y (k + 2) - Y (k + 1))) (k : Fin 3) :
    G * sr2b W N k ≤ ∑ c, sr2M W N k c * Y c := by
  rw [sr2M_row]; exact h k

/-- The same, as instantiated by the contact-era `sr_retained_side` (whose conclusion is stated
for an arbitrary triple `(k, i, j)`). -/
theorem sr2Rows_of_retained' (W N Y : Fin 3 → ℝ) (G : ℝ)
    (h : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j → G * (W i * N j + W j * N i) ≤
      max (2 - W i - W j) (((W i - W k) * N j + (W j - W k) * N i) / N k) * Y k +
        (W i - W j) * (Y j - Y i)) (k : Fin 3) :
    G * sr2b W N k ≤ ∑ c, sr2M W N k c * Y c := by
  apply sr2Rows_of_retained
  intro k
  exact h k (k + 1) (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide)

/-- **The dual contradiction.** -/
theorem sr2Dual_core (M : Fin 3 → Fin 3 → ℝ) (a b y u : Fin 3 → ℝ) (T : ℝ)
    (hy : ∀ c, 0 ≤ y c) (hu : ∀ r, 0 ≤ u r)
    (hMy : ∀ r, b r ≤ ∑ c, M r c * y c) (hay : ∑ c, a c * y c ≤ T)
    (hcol : ∀ c, ∑ r, u r * M r c ≤ a c) (hval : T < ∑ r, u r * b r) : False := by
  have h1 : ∑ r, u r * b r ≤ ∑ r, u r * ∑ c, M r c * y c :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hMy r) (hu r)
  have h2 : ∑ r, u r * ∑ c, M r c * y c = ∑ c, (∑ r, u r * M r c) * y c := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
  have h3 : ∑ c, (∑ r, u r * M r c) * y c ≤ ∑ c, a c * y c :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hcol c) (hy c)
  linarith

/-- A linear-fractional function is at most the larger endpoint value. -/
theorem sr2Ratio_le_max {p0 p1 q0 q1 l : ℝ} (hq0 : 0 < q0) (hq1 : 0 < q1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    ((1 - l) * p0 + l * p1) / ((1 - l) * q0 + l * q1) ≤ max (p0 / q0) (p1 / q1) := by
  have hq : 0 < (1 - l) * q0 + l * q1 := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp [hq0]
    · nlinarith
  rw [div_le_iff₀ hq]
  have a0 : p0 ≤ max (p0 / q0) (p1 / q1) * q0 := by
    rw [← div_le_iff₀ hq0]; exact le_max_left _ _
  have a1 : p1 ≤ max (p0 / q0) (p1 / q1) * q1 := by
    rw [← div_le_iff₀ hq1]; exact le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left a0 (by linarith : (0:ℝ) ≤ 1 - l),
    mul_le_mul_of_nonneg_left a1 hl0]

/-- The convex combination of two vectors. -/
def sr2Mix (l : ℝ) (N0 N1 : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (1 - l) * N0 i + l * N1 i

/-- On a segment of positive weights each column of `M(N)` is dominated entrywise by the same
column at one endpoint. -/
theorem sr2M_col_endpoint (W N0 N1 : Fin 3 → ℝ) (hN0 : ∀ i, 0 < N0 i) (hN1 : ∀ i, 0 < N1 i)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (c : Fin 3) :
    (∀ r, sr2M W (sr2Mix l N0 N1) r c ≤ sr2M W N0 r c) ∨
      (∀ r, sr2M W (sr2Mix l N0 N1) r c ≤ sr2M W N1 r c) := by
  have hdiag : sr2M W (sr2Mix l N0 N1) c c ≤ max (sr2M W N0 c c) (sr2M W N1 c c) := by
    simp only [sr2M, ite_true, sr2Mix]
    set A := 2 - W (c + 1) - W (c + 2)
    set α := W (c + 1) - W c
    set β := W (c + 2) - W c
    have hr := sr2Ratio_le_max (p0 := α * N0 (c + 2) + β * N0 (c + 1))
      (p1 := α * N1 (c + 2) + β * N1 (c + 1)) (hN0 c) (hN1 c) hl0 hl1
    have e : α * ((1 - l) * N0 (c + 2) + l * N1 (c + 2)) + β * ((1 - l) * N0 (c + 1) +
        l * N1 (c + 1)) = (1 - l) * (α * N0 (c + 2) + β * N0 (c + 1)) +
        l * (α * N1 (c + 2) + β * N1 (c + 1)) := by ring
    rw [e]
    apply max_le
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · refine hr.trans (max_le ?_ ?_)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
  have hoff : ∀ N N' : Fin 3 → ℝ, ∀ r, r ≠ c → sr2M W N r c = sr2M W N' r c := by
    intro N N' r hr; simp [sr2M, hr.symm]
  rcases le_total (sr2M W N1 c c) (sr2M W N0 c c) with h | h
  · left; intro r
    by_cases hr : r = c
    · subst hr; exact hdiag.trans (max_le le_rfl h)
    · exact (hoff _ _ r hr).le
  · right; intro r
    by_cases hr : r = c
    · subst hr; exact hdiag.trans (max_le h le_rfl)
    · exact (hoff _ _ r hr).le

theorem sr2b_mix (W N0 N1 u : Fin 3 → ℝ) (l : ℝ) :
    ∑ r, u r * sr2b W (sr2Mix l N0 N1) r =
      (1 - l) * ∑ r, u r * sr2b W N0 r + l * ∑ r, u r * sr2b W N1 r := by
  simp only [sr2b, sr2Mix, Fin.sum_univ_three]; ring

/-- **The direct choice `(a, b) = (N, w)`** with one multiplier `u` for the interval: the
endpoint checks at `N₀ = N(lo)`, `N₁ = N(hi)` and convexity of `T*` exclude every
`N = (1 − λ)N₀ + λN₁`. -/
theorem sr2Dual_direct (W N0 N1 w u y : Fin 3 → ℝ) (T0 T1 T l : ℝ)
    (hN0 : ∀ i, 0 < N0 i) (hN1 : ∀ i, 0 < N1 i) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hu : ∀ r, 0 ≤ u r)
    (hcol0 : ∀ c, ∑ r, u r * sr2M W N0 r c ≤ w c)
    (hcol1 : ∀ c, ∑ r, u r * sr2M W N1 r c ≤ w c)
    (hval0 : T0 < ∑ r, u r * sr2b W N0 r) (hval1 : T1 < ∑ r, u r * sr2b W N1 r)
    (hT : T ≤ (1 - l) * T0 + l * T1)
    (hy : ∀ c, 0 ≤ y c) (hMy : ∀ r, sr2b W (sr2Mix l N0 N1) r ≤
      ∑ c, sr2M W (sr2Mix l N0 N1) r c * y c)
    (hwy : ∑ c, w c * y c ≤ T) : False := by
  refine sr2Dual_core (sr2M W (sr2Mix l N0 N1)) w (sr2b W (sr2Mix l N0 N1)) y u T hy hu hMy hwy
    (fun c => ?_) ?_
  · rcases sr2M_col_endpoint W N0 N1 hN0 hN1 hl0 hl1 c with h | h
    · exact (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hu r)).trans (hcol0 c)
    · exact (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hu r)).trans (hcol1 c)
  · rw [sr2b_mix]
    nlinarith [mul_le_mul_of_nonneg_left hval0.le (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left hval1.le hl0]

/-- **The interchanged choice `(a, b) = (w, N)`**: constant matrix `M(w)`, multipliers
interpolated linearly between the endpoint multipliers `u₀`, `u₁`. -/
theorem sr2Dual_inter (W w N0 N1 u0 u1 y : Fin 3 → ℝ) (T0 T1 T l : ℝ)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hu0 : ∀ r, 0 ≤ u0 r) (hu1 : ∀ r, 0 ≤ u1 r)
    (hcol0 : ∀ c, ∑ r, u0 r * sr2M W w r c ≤ N0 c)
    (hcol1 : ∀ c, ∑ r, u1 r * sr2M W w r c ≤ N1 c)
    (hval0 : T0 < ∑ r, u0 r * sr2b W w r) (hval1 : T1 < ∑ r, u1 r * sr2b W w r)
    (hT : T ≤ (1 - l) * T0 + l * T1)
    (hy : ∀ c, 0 ≤ y c) (hMy : ∀ r, sr2b W w r ≤ ∑ c, sr2M W w r c * y c)
    (hNy : ∑ c, sr2Mix l N0 N1 c * y c ≤ T) : False := by
  refine sr2Dual_core (sr2M W w) (sr2Mix l N0 N1) (sr2b W w) y (sr2Mix l u0 u1) T hy
    (fun r => by
      simp only [sr2Mix]
      exact add_nonneg (mul_nonneg (by linarith) (hu0 r)) (mul_nonneg hl0 (hu1 r)))
    hMy hNy (fun c => ?_) ?_
  · have e : ∑ r, sr2Mix l u0 u1 r * sr2M W w r c =
        (1 - l) * ∑ r, u0 r * sr2M W w r c + l * ∑ r, u1 r * sr2M W w r c := by
      simp only [sr2Mix, Fin.sum_univ_three]; ring
    rw [e]; simp only [sr2Mix]
    nlinarith [mul_le_mul_of_nonneg_left (hcol0 c) (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left (hcol1 c) hl0]
  · have e : ∑ r, sr2Mix l u0 u1 r * sr2b W w r =
        (1 - l) * ∑ r, u0 r * sr2b W w r + l * ∑ r, u1 r * sr2b W w r := by
      simp only [sr2Mix, Fin.sum_univ_three]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hval0.le (by linarith : (0:ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left hval1.le hl0]

/-- The tilted cost `T*(v)` (cap.md §6), for a list of vertex data `(A, Z, T)`:
`C·max(0, max_x (A_x + v Z_x + θ T_x)) − θ h v − credit`. -/
noncomputable def sr2Tstar (C θ h credit : ℝ) (verts : List (ℝ × ℝ × ℝ)) (v : ℝ) : ℝ :=
  C * (verts.map fun x => x.1 + v * x.2.1 + θ * x.2.2).foldr max 0 - θ * h * v - credit

private theorem sr2Fold_convex (L : List (ℝ × ℝ × ℝ)) (θ v0 v1 l : ℝ) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) :
    (L.map fun x => x.1 + ((1 - l) * v0 + l * v1) * x.2.1 + θ * x.2.2).foldr max 0 ≤
      (1 - l) * (L.map fun x => x.1 + v0 * x.2.1 + θ * x.2.2).foldr max 0 +
      l * (L.map fun x => x.1 + v1 * x.2.1 + θ * x.2.2).foldr max 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.foldr_cons]
    set m0 := (L.map fun x => x.1 + v0 * x.2.1 + θ * x.2.2).foldr max 0
    set m1 := (L.map fun x => x.1 + v1 * x.2.1 + θ * x.2.2).foldr max 0
    have h1l : 0 ≤ 1 - l := by linarith
    apply max_le
    · have a0 := mul_le_mul_of_nonneg_left (le_max_left (x.1 + v0 * x.2.1 + θ * x.2.2) m0) h1l
      have a1 := mul_le_mul_of_nonneg_left (le_max_left (x.1 + v1 * x.2.1 + θ * x.2.2) m1) hl0
      nlinarith
    · have a0 := mul_le_mul_of_nonneg_left (le_max_right (x.1 + v0 * x.2.1 + θ * x.2.2) m0) h1l
      have a1 := mul_le_mul_of_nonneg_left (le_max_right (x.1 + v1 * x.2.1 + θ * x.2.2) m1) hl0
      linarith

/-- `T*` is convex (only the inequality at a convex combination is needed). -/
theorem sr2Tstar_convex (C θ h credit : ℝ) (verts : List (ℝ × ℝ × ℝ)) (hC : 0 ≤ C)
    (v0 v1 l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    sr2Tstar C θ h credit verts ((1 - l) * v0 + l * v1) ≤
      (1 - l) * sr2Tstar C θ h credit verts v0 + l * sr2Tstar C θ h credit verts v1 := by
  unfold sr2Tstar
  have := mul_le_mul_of_nonneg_left (sr2Fold_convex verts θ v0 v1 l hl0 hl1) hC
  nlinarith

end Sr2Rows

end Modular
end APSPResearch
