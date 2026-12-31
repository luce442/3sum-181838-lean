/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvBBase of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapDualSound
import Submission.Egret.ModSr2CapSound3
import Submission.Egret.ModSr2CapCheck
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part B: helpers, `region` and `tangent` (ModSr2CapIvBBase)

* Membership helpers for the `Sr2Cap` interval operations (prefix `sr2IvB_`).
* `sr2IvHull xs x`: `x` lies in every closed half space `a·y ≤ c` containing the real points
  `xs` (the form produced by `sr2Sector_cover` and `sr2Hull_lin`).
* `sr2IvB_region`: the intervals of `region cuts sign a b` enclose the real points
  `sr2IvRegion cuts sign a b`: the cut vertices `sr2V (j/n) (cut_j/1000)` for `j = a..b`,
  followed by `sr2V (a/n) 0, sr2V (b/n) 0` (`sign = 1`) or `![1,0,0]` (otherwise).
* `sr2IvB_tangent`: `tangent box du dv pts = some (box', pts')` changes only `B` and `C`;
  with `δ_i = (du/1000)·pd_i + (dv/1000)·hd_i` it encloses `B_i + δ_i > 0`,
  `ω_i = (B_i − δ_i)/(B_i + δ_i) > 0`, the new `C ≥ C + (du/1000)²R + (dv/1000)²h` (a point),
  and the vertices `x_i / ω_i`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBBase

theorem sr2IvB_T : (0 : ℝ) < (srTick : ℝ) := srTick_real_pos

theorem sr2IvB_mem_ofQ {a b : ℤ} (hb : 0 < b) : (ofQ a b).mem ((a : ℝ) / (b : ℝ)) :=
  mem_ofDiv hb

theorem sr2IvB_mem_ofI (n : ℤ) : (ofI n).mem (n : ℝ) := mem_ofInt n

theorem sr2IvB_mem_addI {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (addI I n).mem (x + n) := by
  obtain ⟨h1, h2⟩ := h
  simp only [addI, mem]; push_cast
  constructor <;> nlinarith

theorem sr2IvB_mem_isub {I : SrIval} {x : ℝ} (n : ℤ) (h : I.mem x) :
    (isub n I).mem ((n : ℝ) - x) := sr2DS_mem_isub h

theorem sr2IvB_mem_divN {I : SrIval} {x : ℝ} {b : ℤ} (hb : 0 < b) (h : I.mem x) :
    (divN I b).mem (x / b) := by
  have := mem_divInt (J := ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩) (b := b) h
    (by simp [divInt, hb])
  exact this.2

theorem sr2IvB_mem_pt (m : ℤ) : (pt m).mem ((m : ℝ) / srTick) := by
  simp only [pt, mem, div_mul_cancel₀ _ sr2IvB_T.ne', le_refl, and_self]

/-- The value of a point interval at its lower end. -/
theorem sr2IvB_mem_loVal {I : SrIval} (h : I.lo = I.hi) : I.mem I.loVal := by
  simp only [mem, loVal, div_mul_cancel₀ _ sr2IvB_T.ne', le_refl, true_and]
  exact_mod_cast h.le

theorem sr2IvB_loVal_le {I : SrIval} {x : ℝ} (h : I.mem x) : I.loVal ≤ x := mem_loVal_le h
theorem sr2IvB_le_hiVal {I : SrIval} {x : ℝ} (h : I.mem x) : x ≤ I.hiVal := mem_le_hiVal h

theorem sr2IvB_loVal_mul (I : SrIval) : I.loVal * srTick = I.lo := by
  simp only [loVal, div_mul_cancel₀ _ sr2IvB_T.ne']

theorem sr2IvB_hiVal_mul (I : SrIval) : I.hiVal * srTick = I.hi := by
  simp only [hiVal, div_mul_cancel₀ _ sr2IvB_T.ne']

/-- `x ≤ y` through `x·T ≤ m ≤ y·T`. -/
theorem sr2IvB_le_of_tick {x y : ℝ} {m : ℝ} (h1 : x * srTick ≤ m) (h2 : m ≤ y * srTick) :
    x ≤ y := le_of_mul_le_mul_right (h1.trans h2) sr2IvB_T

/-- Values of `posMaxL`: a point, nonnegative, above every enclosed real. -/
theorem sr2IvB_posMaxL_pt (Is : List SrIval) : (posMaxL Is).lo = (posMaxL Is).hi := rfl

private theorem sr2IvB_foldl_max_ge (Is : List SrIval) (m : ℤ) :
    m ≤ Is.foldl (fun m I => max m I.hi) m := by
  induction Is generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)

private theorem sr2IvB_foldl_max_mem (Is : List SrIval) (m : ℤ) {J : SrIval} (hJ : J ∈ Is) :
    J.hi ≤ Is.foldl (fun m I => max m I.hi) m := by
  induction Is generalizing m with
  | nil => simp at hJ
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hJ with h | h
    · subst h; exact (le_max_right _ _).trans (sr2IvB_foldl_max_ge _ _)
    · exact ih _ h

theorem sr2IvB_posMaxL_nonneg (Is : List SrIval) : 0 ≤ (posMaxL Is).loVal := by
  have : (0 : ℤ) ≤ (posMaxL Is).lo := sr2IvB_foldl_max_ge Is 0
  exact div_nonneg (by exact_mod_cast this) sr2IvB_T.le

theorem sr2IvB_posMaxL_ge {Is : List SrIval} {J : SrIval} (hJ : J ∈ Is) {x : ℝ} (hx : J.mem x) :
    x ≤ (posMaxL Is).loVal := by
  have h1 : J.hi ≤ (posMaxL Is).lo := sr2IvB_foldl_max_mem Is 0 hJ
  have h2 : (J.hi : ℝ) ≤ (posMaxL Is).lo := by exact_mod_cast h1
  exact sr2IvB_le_of_tick hx.2 (by rw [sr2IvB_loVal_mul]; exact h2)

/-- Values of `minLo`: a point below every lower end. -/
private theorem sr2IvB_foldl_min_le (Is : List SrIval) (m : ℤ) :
    Is.foldl (fun m I => min m I.lo) m ≤ m := by
  induction Is generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)

private theorem sr2IvB_foldl_min_mem (Is : List SrIval) (m : ℤ) {J : SrIval} (hJ : J ∈ Is) :
    Is.foldl (fun m I => min m I.lo) m ≤ J.lo := by
  induction Is generalizing m with
  | nil => simp at hJ
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hJ with h | h
    · subst h; exact (sr2IvB_foldl_min_le _ _).trans (min_le_right _ _)
    · exact ih _ h

theorem sr2IvB_minLo_pt (a : SrIval) (l : List SrIval) : (minLo a l).lo = (minLo a l).hi := rfl

theorem sr2IvB_minLo_le_a (a : SrIval) (l : List SrIval) : (minLo a l).lo ≤ a.lo :=
  sr2IvB_foldl_min_le l a.lo

theorem sr2IvB_minLo_le_mem (a : SrIval) (l : List SrIval) {J : SrIval} (hJ : J ∈ l) :
    (minLo a l).lo ≤ J.lo := sr2IvB_foldl_min_mem l a.lo hJ

/-- A real above the lower end of an interval is above `(minLo a l).loVal`. -/
theorem sr2IvB_minLo_le {a : SrIval} {l : List SrIval} {x : ℝ} (hx : a.mem x) :
    (minLo a l).loVal ≤ x := by
  have h1 : ((minLo a l).lo : ℝ) ≤ a.lo := by exact_mod_cast sr2IvB_minLo_le_a a l
  exact sr2IvB_le_of_tick (by rw [sr2IvB_loVal_mul]; exact h1) hx.1

theorem sr2IvB_minLo_le' {a : SrIval} {l : List SrIval} {J : SrIval} (hJ : J ∈ l) {x : ℝ}
    (hx : J.mem x) : (minLo a l).loVal ≤ x := by
  have h1 : ((minLo a l).lo : ℝ) ≤ J.lo := by exact_mod_cast sr2IvB_minLo_le_mem a l hJ
  exact sr2IvB_le_of_tick (by rw [sr2IvB_loVal_mul]; exact h1) hx.1

/-- `lower I` encloses its own lower end and lies below every enclosed real. -/
theorem sr2IvB_lower_le {I : SrIval} {x : ℝ} (hx : I.mem x) : (lower I).loVal ≤ x :=
  show I.loVal ≤ x from mem_loVal_le hx

theorem sr2IvB_lower_mem (I : SrIval) : (lower I).mem (lower I).loVal :=
  sr2IvB_mem_loVal rfl

theorem sr2IvB_upper_ge {I : SrIval} {x : ℝ} (hx : I.mem x) : x ≤ (upper I).loVal :=
  show x ≤ I.hiVal from mem_le_hiVal hx

/-! ## Convex hulls in half-space form -/

/-- `x` lies in every closed half space containing the points `xs`. -/
def sr2IvHull (xs : List (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Prop :=
  ∀ (a : Fin 3 → ℝ) (c : ℝ), (∀ y ∈ xs, sr2Dot a y ≤ c) → sr2Dot a x ≤ c

theorem sr2IvHull_of_mem {xs : List (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : x ∈ xs) : sr2IvHull xs x :=
  fun _ _ h => h x hx

/-- A nonnegative functional on a hull point is bounded by its largest vertex value (with 0). -/
theorem sr2IvHull_le {xs : List (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : sr2IvHull xs x)
    (a : Fin 3 → ℝ) (c : ℝ) (h : ∀ y ∈ xs, sr2Dot a y ≤ c) : sr2Dot a x ≤ c := hx a c h

/-- Coordinatewise scaling maps hulls to hulls. -/
theorem sr2IvHull_scale {xs : List (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : sr2IvHull xs x)
    (w : Fin 3 → ℝ) :
    sr2IvHull (xs.map fun y i => y i / w i) (fun i => x i / w i) := by
  intro a c h
  have e : ∀ y : Fin 3 → ℝ, sr2Dot a (fun i => y i / w i) = sr2Dot (fun i => a i / w i) y := by
    intro y; simp only [sr2Dot]; ring
  rw [e]
  refine hx _ c fun y hy => ?_
  rw [← e]
  exact h _ (List.mem_map.mpr ⟨y, hy, rfl⟩)

/-- Enclosed real vertices: `sr2DSmem` pointwise along the two lists. -/
abbrev sr2IvPts (Is : List V3) (xs : List (Fin 3 → ℝ)) : Prop := List.Forall₂ sr2DSmem Is xs

/-! ## `region` -/

/-- The real vertices of `region cuts sign a b`. -/
noncomputable def sr2IvRegion (cuts : List ℤ) (sign : ℤ) (a b : ℕ) : List (Fin 3 → ℝ) :=
  (List.range (b + 1 - a)).map (fun k =>
      sr2V (((a + k : ℕ) : ℝ) / ((cuts.length : ℝ) - 1)) ((cuts.getD (a + k) 0 : ℝ) / 1000)) ++
    (if sign = 1 then [sr2V ((a : ℝ) / ((cuts.length : ℝ) - 1)) 0,
        sr2V ((b : ℝ) / ((cuts.length : ℝ) - 1)) 0]
      else [![1, 0, 0]])

theorem sr2IvB_vertex_mem {p t : SrIval} {pr tr : ℝ} (hp : p.mem pr) (ht : t.mem tr) :
    sr2DSmem ⟨p, mul (isub 1 p) t, mul (isub 1 p) (isub 1 t)⟩ (sr2V tr pr) := by
  have h1 := sr2IvB_mem_isub 1 hp
  have h2 := sr2IvB_mem_isub 1 ht
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simpa [sr2V] using hp
  · simpa [sr2V] using mem_mul h1 ht
  · simpa [sr2V] using mem_mul h1 h2

theorem sr2IvB_region (cuts : List ℤ) (sign : ℤ) (a b : ℕ) (hlen : 2 ≤ cuts.length) :
    sr2IvPts (region cuts sign a b) (sr2IvRegion cuts sign a b) := by
  have hn : (0 : ℤ) < (cuts.length : ℤ) - 1 := by omega
  have hnr : (((cuts.length : ℤ) - 1 : ℤ) : ℝ) = (cuts.length : ℝ) - 1 := by push_cast; ring
  have ht : ∀ j : ℕ, (ofQ (j : ℤ) ((cuts.length : ℤ) - 1)).mem ((j : ℝ) / ((cuts.length : ℝ) - 1)) := by
    intro j
    have := sr2IvB_mem_ofQ (a := (j : ℤ)) hn
    rw [hnr] at this; exact_mod_cast this
  unfold region sr2IvRegion
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro k _
    have hc := sr2IvB_mem_ofQ (a := cuts.getD (a + k) 0) (b := 1000) (by norm_num)
    push_cast at hc
    have := sr2IvB_vertex_mem hc (ht (a + k))
    push_cast at this ⊢
    exact this
  · split_ifs
    · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · have := sr2IvB_vertex_mem (sr2IvB_mem_ofI 0) (ht a); push_cast at this; exact this
      · have := sr2IvB_vertex_mem (sr2IvB_mem_ofI 0) (ht b); push_cast at this; exact this
    · refine List.Forall₂.cons ⟨?_, ?_, ?_⟩ List.Forall₂.nil
      · simpa using sr2IvB_mem_ofI 1
      · simpa using sr2IvB_mem_ofI 0
      · simpa using sr2IvB_mem_ofI 0

end Sr2IvBBase

end Modular
end APSPResearch
