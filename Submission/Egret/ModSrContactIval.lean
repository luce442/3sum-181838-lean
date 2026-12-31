/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSrContactIval of the Egret APSP proof (verifier PR #444). -/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
set_option maxHeartbeats 1800000

/-!
# Outward Integer Interval Arithmetic & Homogeneous Simplex-Ratio Enclosures (ModSrContactIval)

Formalizes the arithmetic and polynomial-enclosure layer of `contacts.md` §5
and `intervals.py` / `contacts.py`:

* **Part 1 (`SrIval`, `srTick = 10^14`)**:
  Computable outward integer interval arithmetic (`ofInt`, `ofDiv`, `neg`, `add`, `sub`, `mul`,
  `sq`, `div`, `divInt`, `mulInt`, `sqrt`, `span`, `posMax2`, `posMax3`, `minLo2`, `piHi`, `cut`)
  with exact soundness theorems against `SrIval.mem I x := (I.lo : ℝ) ≤ x * srTick ∧ x * srTick ≤ I.hi`.

* **Part 2 (`SrForm`)**:
  Homogeneous ternary forms represented as triangular lists of integer rows (`List (List ℤ)`),
  with exact ring operations (`formAdd`, `formSub`, `formSmul`, `formMul`), exact midpoint bisection
  (`shift01`, `swap01`, `swap02`, `cyc`, `split01..split02`), nonnegativity test, and
  convex-combination simplex-ratio enclosure `srBoundRatio` with `srBoundRatio_sound`.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Part 1: Outward Integer Interval Arithmetic (`SrIval`, `TICK = 10^14`) -/

def srTickNat : ℕ := 100000000000000
def srTick : ℤ := 100000000000000

lemma srTick_pos : (0 : ℤ) < srTick := by decide
lemma srTick_real_pos : (0 : ℝ) < (srTick : ℝ) := by norm_num [srTick]

/-- Floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` coincides with floor division for `b > 0`). -/
def srFloorDiv (a b : ℤ) : ℤ := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def srCeilDiv (a b : ℤ) : ℤ := -((-a) / b)

lemma srFloorDiv_mul_le (a b : ℤ) (hb : 0 < b) :
    (srFloorDiv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  have h : a / b * b ≤ a := by
    have h1 := Int.mul_ediv_add_emod a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
    nlinarith
  exact_mod_cast h

lemma le_srCeilDiv_mul (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) ≤ (srCeilDiv a b : ℝ) * (b : ℝ) := by
  have h := srFloorDiv_mul_le (-a) b hb
  simp only [srCeilDiv, srFloorDiv, Int.cast_neg] at h ⊢
  linarith

/-- Outward integer interval `[lo / srTick, hi / srTick]`. -/
structure SrIval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace SrIval

def mem (I : SrIval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * (srTick : ℝ) ∧ x * (srTick : ℝ) ≤ (I.hi : ℝ)

noncomputable def loVal (I : SrIval) : ℝ := (I.lo : ℝ) / (srTick : ℝ)
noncomputable def hiVal (I : SrIval) : ℝ := (I.hi : ℝ) / (srTick : ℝ)

lemma mem_iff_bounds (I : SrIval) (x : ℝ) :
    I.mem x ↔ I.loVal ≤ x ∧ x ≤ I.hiVal := by
  simp only [mem, loVal, hiVal, div_le_iff₀ srTick_real_pos, le_div_iff₀ srTick_real_pos]

lemma mem_loVal_le {I : SrIval} {x : ℝ} (h : I.mem x) : I.loVal ≤ x :=
  ((mem_iff_bounds I x).mp h).1

lemma mem_le_hiVal {I : SrIval} {x : ℝ} (h : I.mem x) : x ≤ I.hiVal :=
  ((mem_iff_bounds I x).mp h).2

lemma pos_of_lo_pos {I : SrIval} {x : ℝ} (hx : I.mem x) (hlo : 0 < I.lo) : 0 < x := by
  have h1 : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
  exact (mul_pos_iff_of_pos_right srTick_real_pos).mp (lt_of_lt_of_le h1 hx.1)

lemma nonneg_of_lo_nonneg {I : SrIval} {x : ℝ} (hx : I.mem x) (hlo : 0 ≤ I.lo) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
  exact nonneg_of_mul_nonneg_left (le_trans h1 hx.1) srTick_real_pos

lemma lt_one_of_hi_lt {I : SrIval} {x : ℝ} (hx : I.mem x) (hhi : I.hi < srTick) : x < 1 := by
  have h1 : (I.hi : ℝ) < (srTick : ℝ) := by exact_mod_cast hhi
  exact (mul_lt_mul_iff_left₀ srTick_real_pos).mp (by linarith [hx.2])

lemma neg_of_hi_neg {I : SrIval} {x : ℝ} (hx : I.mem x) (hhi : I.hi < 0) : x < 0 := by
  have h1 : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
  nlinarith [hx.2, srTick_real_pos]

def ofInt (n : ℤ) : SrIval := ⟨n * srTick, n * srTick⟩
def zero : SrIval := ⟨0, 0⟩
def one : SrIval := ⟨srTick, srTick⟩
def half : SrIval := ⟨srTick / 2, srTick / 2⟩
def ofDiv (a b : ℤ) : SrIval := ⟨srFloorDiv (a * srTick) b, srCeilDiv (a * srTick) b⟩
def piHi : SrIval := ofDiv 22 7
def cut : SrIval := ofDiv 245 1000

lemma mem_ofInt (n : ℤ) : (ofInt n).mem (n : ℝ) := by simp [mem, ofInt]
lemma mem_zero : zero.mem 0 := by simp [mem, zero]
lemma mem_one : one.mem 1 := by simp [mem, one]
lemma mem_half : half.mem (1 / 2 : ℝ) := by simp only [mem, half, srTick]; norm_num

lemma mem_ofDiv {a b : ℤ} (hb : 0 < b) : (ofDiv a b).mem ((a : ℝ) / (b : ℝ)) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · have h1 := srFloorDiv_mul_le (a * srTick) b hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hbr]; push_cast at h1 ⊢; exact h1
  · have h2 := le_srCeilDiv_mul (a * srTick) b hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hbr]; push_cast at h2 ⊢; exact h2

lemma pi_lt_22_div_7 : Real.pi < (22 : ℝ) / 7 := by linarith [Real.pi_lt_d4]
lemma mem_piHi : piHi.mem ((22 : ℝ) / 7) := by simpa [piHi] using mem_ofDiv (a := 22) (b := 7) (by decide)
lemma mem_cut : cut.mem ((245 : ℝ) / 1000) := by simpa [cut] using mem_ofDiv (a := 245) (b := 1000) (by decide)

def neg (I : SrIval) : SrIval := ⟨-I.hi, -I.lo⟩
def add (I J : SrIval) : SrIval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : SrIval) : SrIval := ⟨I.lo - J.hi, I.hi - J.lo⟩
def lower (I : SrIval) : SrIval := ⟨I.lo, I.lo⟩
def upper (I : SrIval) : SrIval := ⟨I.hi, I.hi⟩
def span (I J : SrIval) : SrIval := ⟨min I.lo J.lo, max I.hi J.hi⟩

def mulInt (n : ℤ) (I : SrIval) : SrIval :=
  if 0 ≤ n then ⟨n * I.lo, n * I.hi⟩ else ⟨n * I.hi, n * I.lo⟩

def divInt (I : SrIval) (b : ℤ) : Option SrIval :=
  if 0 < b then some ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩ else none

def mul (I J : SrIval) : SrIval :=
  if 0 ≤ I.lo ∧ 0 ≤ J.lo then
    ⟨srFloorDiv (I.lo * J.lo) srTick, srCeilDiv (I.hi * J.hi) srTick⟩
  else
    let p1 := I.lo * J.lo; let p2 := I.lo * J.hi
    let p3 := I.hi * J.lo; let p4 := I.hi * J.hi
    ⟨srFloorDiv (min (min p1 p2) (min p3 p4)) srTick,
     srCeilDiv (max (max p1 p2) (max p3 p4)) srTick⟩

def sq (I : SrIval) : SrIval :=
  if 0 ≤ I.lo then mul I I
  else if I.hi < 0 then mul (neg I) (neg I)
  else let m := max (-I.lo) I.hi; ⟨0, srCeilDiv (m * m) srTick⟩

def div (I J : SrIval) : Option SrIval :=
  if 0 < J.lo then
    let a := if 0 ≤ I.lo then J.hi else J.lo
    let d := if 0 ≤ I.hi then J.lo else J.hi
    some ⟨srFloorDiv (I.lo * srTick) a, srCeilDiv (I.hi * srTick) d⟩
  else none

def sqrt (I : SrIval) : Option SrIval :=
  if 0 ≤ I.lo ∧ I.lo ≤ I.hi then
    some ⟨(Nat.sqrt (I.lo.toNat * srTickNat) : ℤ), (Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℤ)⟩
  else none

def posMax2 (I J : SrIval) : SrIval := let m := max 0 (max I.hi J.hi); ⟨m, m⟩
def posMax3 (I J K : SrIval) : SrIval := let m := max 0 (max I.hi (max J.hi K.hi)); ⟨m, m⟩
def minLo2 (I J : SrIval) : SrIval := let m := min I.lo J.lo; ⟨m, m⟩

lemma mem_neg {I : SrIval} {x : ℝ} (h : I.mem x) : (neg I).mem (-x) := by
  simp only [mem, neg, Int.cast_neg, neg_mul]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma mem_add {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (add I J).mem (x + y) := by
  simp only [mem, add, Int.cast_add, add_mul]; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma mem_sub {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (sub I J).mem (x - y) := by
  simp only [mem, sub, Int.cast_sub, sub_mul]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

lemma mem_mulInt {n : ℤ} {I : SrIval} {x : ℝ} (hx : I.mem x) : (mulInt n I).mem ((n : ℝ) * x) := by
  unfold mulInt; split_ifs with hn
  · have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [mem, Int.cast_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hnr, mul_le_mul_of_nonneg_left hx.2 hnr⟩
  · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hn)
    simp only [mem, Int.cast_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hnr, mul_le_mul_of_nonpos_left hx.1 hnr⟩

lemma mem_divInt {I J : SrIval} {b : ℤ} {x : ℝ} (hx : I.mem x)
    (hdiv : divInt I b = some J) : 0 < b ∧ J.mem (x / (b : ℝ)) := by
  unfold divInt at hdiv
  split_ifs at hdiv with hb
  · injection hdiv with hJ; subst hJ
    have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    refine ⟨hb, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hbr]; exact (srFloorDiv_mul_le I.lo b hb).trans hx.1
    · rw [div_mul_eq_mul_div, div_le_iff₀ hbr]; exact hx.2.trans (le_srCeilDiv_mul I.hi b hb)

private lemma mul_bounds_four {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlo : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy)
  have hhi : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx1 hy).trans (le_max_left _ _)
  have ha1 : min (a * c) (a * d) ≤ a * y := by
    rcases le_total 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha)
  have hb1 : min (b * c) (b * d) ≤ b * y := by
    rcases le_total 0 b with hb | hb
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hb)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hb)
  have ha2 : a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 ha).trans (le_max_left _ _)
  have hb2 : b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb | hb
    · exact (mul_le_mul_of_nonneg_left hy2 hb).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 hb).trans (le_max_left _ _)
  exact ⟨(min_le_min ha1 hb1).trans hlo, hhi.trans (max_le_max ha2 hb2)⟩

lemma mem_mul {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (mul I J).mem (x * y) := by
  have hT := srTick_real_pos
  unfold mul; split_ifs with hnn
  · have hI0 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hnn.1
    have hJ0 : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hnn.2
    have hlo := srFloorDiv_mul_le (I.lo * J.lo) srTick srTick_pos
    have hhi := le_srCeilDiv_mul (I.hi * J.hi) srTick srTick_pos
    have h1 := mul_le_mul hx.1 hy.1 hJ0 (hI0.trans hx.1)
    have h2 := mul_le_mul hx.2 hy.2 (hJ0.trans hy.1) (hI0.trans (hx.1.trans hx.2))
    push_cast at hlo hhi; constructor <;> nlinarith
  · obtain ⟨hb1, hb2⟩ := mul_bounds_four hx.1 hx.2 hy.1 hy.2
    have hlo := srFloorDiv_mul_le (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) srTick srTick_pos
    have hhi := le_srCeilDiv_mul (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) srTick srTick_pos
    push_cast at hlo hhi; constructor <;> nlinarith

lemma mem_sq {I : SrIval} {x : ℝ} (hx : I.mem x) : (sq I).mem (x ^ 2) := by
  rw [pow_two]; unfold sq; split_ifs with h1 h2
  · exact mem_mul hx hx
  · simpa [neg_mul_neg] using mem_mul (mem_neg hx) (mem_neg hx)
  · have hT := srTick_real_pos
    set m : ℤ := max (-I.lo) I.hi
    have habs : |x * (srTick : ℝ)| ≤ (m : ℝ) := by
      rw [abs_le]
      have hL : -(I.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left (-I.lo) I.hi
      have hR : (I.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-I.lo) I.hi
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq : (x * (srTick : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x * (srTick : ℝ))]) habs
    have hhi := le_srCeilDiv_mul (m * m) srTick srTick_pos
    push_cast at hhi
    exact ⟨by simp only [Int.cast_zero]; exact mul_nonneg (mul_self_nonneg x) hT.le, by nlinarith⟩

lemma mem_div {I J K : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y)
    (hdiv : div I J = some K) : 0 < y ∧ K.mem (x / y) := by
  unfold div at hdiv
  by_cases hJ : 0 < J.lo
  · simp only [hJ, ↓reduceIte, Option.some.injEq] at hdiv
    subst hdiv
    have hypos : 0 < y := pos_of_lo_pos hy hJ
    have hT := srTick_real_pos
    have hJlo : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
    have hJhi : 0 < J.hi := by exact_mod_cast (lt_of_lt_of_le hJlo (hy.1.trans hy.2))
    have hxy : (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) = (x * (srTick : ℝ)) * (srTick : ℝ) := by
      field_simp [hypos.ne']
    refine ⟨hypos, ?_, ?_⟩
    · set a : ℤ := if 0 ≤ I.lo then J.hi else J.lo
      have ha_pos : 0 < a := by dsimp [a]; split_ifs <;> assumption
      have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hlo := srFloorDiv_mul_le (I.lo * srTick) a ha_pos; push_cast at hlo
      have h1 : (I.lo : ℝ) * (srTick : ℝ) ≤ (x / y * (srTick : ℝ)) * (a : ℝ) := by
        by_cases hI : 0 ≤ I.lo
        · have hx0 : 0 ≤ x / y * (srTick : ℝ) := by
            have := nonneg_of_lo_nonneg hx hI; positivity
          have hae : a = J.hi := ite_eq_left_iff.mpr fun h => absurd hI h; rw [hae]
          have hstep : (I.lo : ℝ) * (srTick : ℝ) ≤ (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) := by
            rw [hxy]; exact mul_le_mul_of_nonneg_right hx.1 hT.le
          exact hstep.trans (mul_le_mul_of_nonneg_left hy.2 hx0)
        · have hI0 : (I.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hI)
          have hae : a = J.lo := ite_eq_right_iff.mpr fun h => absurd h hI; rw [hae]
          have hm1 : (I.lo : ℝ) * (y * (srTick : ℝ)) ≤ (I.lo : ℝ) * (J.lo : ℝ) :=
            mul_le_mul_of_nonpos_left hy.1 hI0
          have hm2 : (I.lo : ℝ) * (J.lo : ℝ) ≤ (x * (srTick : ℝ)) * (J.lo : ℝ) :=
            mul_le_mul_of_nonneg_right hx.1 hJlo.le
          have hstep : (I.lo : ℝ) * (srTick : ℝ) * (y * (srTick : ℝ)) ≤
              (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) * (J.lo : ℝ) := by
            rw [hxy]; nlinarith [hm1, hm2, hT]
          nlinarith [mul_pos hypos hT]
      nlinarith
    · set d : ℤ := if 0 ≤ I.hi then J.lo else J.hi
      have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> assumption
      have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hhi := le_srCeilDiv_mul (I.hi * srTick) d hd_pos; push_cast at hhi
      have h2 : (x / y * (srTick : ℝ)) * (d : ℝ) ≤ (I.hi : ℝ) * (srTick : ℝ) := by
        by_cases hI : 0 ≤ I.hi
        · have hI0 : (0 : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI
          have hde : d = J.lo := ite_eq_left_iff.mpr fun h => absurd hI h; rw [hde]
          have hstep : (x / y * (srTick : ℝ)) * (J.lo : ℝ) * (y * (srTick : ℝ)) ≤
              (I.hi : ℝ) * (srTick : ℝ) * (y * (srTick : ℝ)) := by
            have hl : (x / y * (srTick : ℝ)) * (J.lo : ℝ) * (y * (srTick : ℝ)) =
                (x * (srTick : ℝ)) * (srTick : ℝ) * (J.lo : ℝ) := by
              calc _ = ((x / y * (srTick : ℝ)) * (y * (srTick : ℝ))) * (J.lo : ℝ) := by ring
                _ = _ := by rw [hxy]
            rw [hl]
            have h1 := mul_le_mul_of_nonneg_right hx.2 (mul_pos hT hJlo).le
            have h2 := mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hI0 hT.le)
            linarith
          nlinarith [mul_pos hypos hT]
        · have hI0 : (I.hi : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hI)
          have hde : d = J.hi := ite_eq_right_iff.mpr fun h => absurd h hI; rw [hde]
          have hxr : x / y * (srTick : ℝ) ≤ 0 := by
            have : x ≤ 0 := by nlinarith [hx.2, hI0, hT]
            exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg this hypos.le) hT.le
          calc (x / y * (srTick : ℝ)) * (J.hi : ℝ)
              ≤ (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) := mul_le_mul_of_nonpos_left hy.2 hxr
            _ = (x * (srTick : ℝ)) * (srTick : ℝ) := hxy
            _ ≤ (I.hi : ℝ) * (srTick : ℝ) := mul_le_mul_of_nonneg_right hx.2 hT.le
      nlinarith
  · simp [hJ] at hdiv

lemma mem_sqrt {I K : SrIval} {x : ℝ} (hx : I.mem x)
    (hsq : sqrt I = some K) : 0 ≤ x ∧ K.mem (Real.sqrt x) := by
  unfold sqrt at hsq
  by_cases hcond : 0 ≤ I.lo ∧ I.lo ≤ I.hi
  · simp only [hcond, and_self, ↓reduceIte, Option.some.injEq] at hsq
    subst hsq
    have hx0 : 0 ≤ x := nonneg_of_lo_nonneg hx hcond.1
    have hT := srTick_real_pos
    have hIlo_eq : (I.lo.toNat : ℤ) = I.lo := Int.toNat_of_nonneg hcond.1
    have hIhi_eq : (I.hi.toNat : ℤ) = I.hi := Int.toNat_of_nonneg (hcond.1.trans hcond.2)
    have hsqx : (Real.sqrt x * (srTick : ℝ)) ^ 2 = (x * (srTick : ℝ)) * (srTick : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hx0]; ring
    refine ⟨hx0, ?_, ?_⟩
    · have hz : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) * (Nat.sqrt (I.lo.toNat * srTickNat) : ℤ)) ≤
          I.lo * srTick := by
        rw [← hIlo_eq, show srTick = (srTickNat : ℤ) from rfl]
        exact_mod_cast Nat.sqrt_le (I.lo.toNat * srTickNat)
      have hreal : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) : ℝ) ^ 2 ≤ (I.lo : ℝ) * (srTick : ℝ) := by
        rw [pow_two]; exact_mod_cast hz
      have hle : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) : ℝ) ^ 2 ≤
          (Real.sqrt x * (srTick : ℝ)) ^ 2 := by
        rw [hsqx]; exact hreal.trans (mul_le_mul_of_nonneg_right hx.1 hT.le)
      exact le_of_sq_le_sq hle (by positivity)
    · have hz : I.hi * srTick <
          ((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) *
          ((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) := by
        rw [← hIhi_eq, show srTick = (srTickNat : ℤ) from rfl]
        exact_mod_cast Nat.lt_succ_sqrt (I.hi.toNat * srTickNat)
      have hreal : (I.hi : ℝ) * (srTick : ℝ) <
          (((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        rw [pow_two]; exact_mod_cast hz
      have hle : (Real.sqrt x * (srTick : ℝ)) ^ 2 ≤
          (((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        rw [hsqx]; exact (mul_le_mul_of_nonneg_right hx.2 hT.le).trans hreal.le
      exact le_of_sq_le_sq hle (by positivity)
  · simp [hcond] at hsq

lemma mem_span_Icc {I J : SrIval} {a b x : ℝ} (ha : I.mem a) (hb : J.mem b)
    (hx : x ∈ Set.Icc a b) : (span I J).mem x := by
  have hT := srTick_real_pos
  simp only [mem, span, Int.cast_min, Int.cast_max]
  exact ⟨(min_le_left _ _).trans (ha.1.trans (mul_le_mul_of_nonneg_right hx.1 hT.le)),
    ((mul_le_mul_of_nonneg_right hx.2 hT.le).trans hb.2).trans (le_max_right _ _)⟩

lemma mem_lower {I : SrIval} : (lower I).mem I.loVal := by
  simp [mem, lower, loVal, div_mul_cancel₀ _ srTick_real_pos.ne']

lemma mem_upper {I : SrIval} : (upper I).mem I.hiVal := by
  simp [mem, upper, hiVal, div_mul_cancel₀ _ srTick_real_pos.ne']

lemma posMax2_nonneg (I J : SrIval) : 0 ≤ (posMax2 I J).loVal := by
  simp only [posMax2, loVal]
  exact div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) (max I.hi J.hi)) srTick_real_pos.le

lemma posMax2_ge_left {I J : SrIval} {x : ℝ} (hx : I.mem x) : x ≤ (posMax2 I J).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hx.2.trans (by exact_mod_cast (le_max_left I.hi J.hi).trans (le_max_right (0 : ℤ) _))

lemma posMax2_ge_right {I J : SrIval} {y : ℝ} (hy : J.mem y) : y ≤ (posMax2 I J).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hy.2.trans (by exact_mod_cast (le_max_right I.hi J.hi).trans (le_max_right (0 : ℤ) _))

lemma posMax3_nonneg (I J K : SrIval) : 0 ≤ (posMax3 I J K).loVal := by
  simp only [posMax3, loVal]
  exact div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) (max I.hi (max J.hi K.hi))) srTick_real_pos.le

lemma posMax3_ge_0 {I J K : SrIval} {x : ℝ} (hx : I.mem x) : x ≤ (posMax3 I J K).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hx.2.trans (by exact_mod_cast (le_max_left I.hi _).trans (le_max_right (0 : ℤ) _))

lemma posMax3_ge_1 {I J K : SrIval} {y : ℝ} (hy : J.mem y) : y ≤ (posMax3 I J K).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hy.2.trans (by exact_mod_cast ((le_max_left J.hi K.hi).trans (le_max_right I.hi _)).trans (le_max_right (0 : ℤ) _))

lemma posMax3_ge_2 {I J K : SrIval} {z : ℝ} (hz : K.mem z) : z ≤ (posMax3 I J K).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hz.2.trans (by exact_mod_cast ((le_max_right J.hi K.hi).trans (le_max_right I.hi _)).trans (le_max_right (0 : ℤ) _))

lemma minLo2_le_left {I J : SrIval} {x : ℝ} (hx : I.mem x) : (minLo2 I J).loVal ≤ x := by
  unfold loVal; rw [div_le_iff₀ srTick_real_pos]
  exact (show ((minLo2 I J).lo : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast min_le_left I.lo J.lo).trans hx.1

lemma minLo2_le_right {I J : SrIval} {y : ℝ} (hy : J.mem y) : (minLo2 I J).loVal ≤ y := by
  unfold loVal; rw [div_le_iff₀ srTick_real_pos]
  exact (show ((minLo2 I J).lo : ℝ) ≤ (J.lo : ℝ) by exact_mod_cast min_le_right I.lo J.lo).trans hy.1

end SrIval

/-! ## Part 2: Homogeneous Ternary Forms (`SrForm`) & Simplex-Ratio Enclosures -/

abbrev SrForm := List (List ℤ)

def evalRow : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: rest, x, y => (a : ℝ) * y ^ rest.length + x * evalRow rest x y

def evalForm : SrForm → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | row :: rest, x, y, z => evalRow row x y + z * evalForm rest x y z

def srIsTri (d : ℕ) (f : SrForm) : Prop :=
  f.length = d + 1 ∧ ∀ c, (hc : c < f.length) → (f[c]'hc).length = d + 1 - c

lemma srIsTri_tail {d : ℕ} {row : List ℤ} {rest : SrForm} (h : srIsTri (d + 1) (row :: rest)) :
    row.length = d + 2 ∧ srIsTri d rest := by
  refine ⟨h.2 0 (by simp), by simpa using h.1, fun c hc => ?_⟩
  have h1 := h.2 (c + 1) (by simpa using Nat.succ_lt_succ hc)
  simpa [Nat.succ_sub_succ] using h1

lemma evalRow_homog (row : List ℤ) (t x y : ℝ) :
    evalRow row (t * x) (t * y) = t ^ (row.length - 1) * evalRow row x y := by
  induction row with
  | nil => simp [evalRow]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalRow]
    | cons b rest' =>
      simp only [evalRow, List.length_cons, Nat.add_sub_cancel] at ih ⊢; rw [ih, mul_pow]; ring

lemma evalForm_homog : ∀ (d : ℕ) (f : SrForm), srIsTri d f →
    ∀ (t x y z : ℝ), evalForm f (t * x) (t * y) (t * z) = t ^ d * evalForm f x y z
  | 0, [r], ⟨_, hlen⟩, t, x, y, z => by
    rcases List.length_eq_one_iff.mp (hlen 0 (by simp)) with ⟨a, rfl⟩
    simp [evalForm, evalRow]
  | d + 1, row :: rest, h, t, x, y, z => by
    obtain ⟨hr0, hrest⟩ := srIsTri_tail h
    simp only [evalForm]
    rw [evalRow_homog, hr0, evalForm_homog d rest hrest t x y z, show d + 2 - 1 = d + 1 by omega]; ring
  | _, [], ⟨hlen, _⟩, _, _, _, _ => by simp at hlen
  | 0, _ :: _ :: _, ⟨hlen, _⟩, _, _, _, _ => by simp at hlen

/-! ### Exact midpoint bisection (`shift01`, `swap01`, `swap02`, `cyc`, `split01..split02`) -/

def mul2Add (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | c :: cs => (a + c) :: mul2Add (2 * c) cs

lemma length_mul2Add (a : ℤ) (cs : List ℤ) : (mul2Add a cs).length = cs.length + 1 := by
  induction cs generalizing a with | nil => rfl | cons c rest ih => simp [mul2Add, ih]

lemma evalRow_mul2Add (a : ℤ) (cs : List ℤ) (u v : ℝ) :
    evalRow (mul2Add a cs) u v = (a : ℝ) * v ^ cs.length + (2 * u + v) * evalRow cs u v := by
  induction cs generalizing a with
  | nil => simp [mul2Add, evalRow]
  | cons c rest ih =>
    simp only [mul2Add, evalRow, length_mul2Add, List.length_cons, ih, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]; ring

def shiftRow : List ℤ → List ℤ
  | [] => []
  | a :: rest => mul2Add a (shiftRow rest)

lemma length_shiftRow (cs : List ℤ) : (shiftRow cs).length = cs.length := by
  induction cs with | nil => rfl | cons a rest ih => simp [shiftRow, length_mul2Add, ih]

lemma evalRow_shiftRow (cs : List ℤ) (u v : ℝ) :
    evalRow (shiftRow cs) u v = evalRow cs (2 * u + v) v := by
  induction cs with
  | nil => rfl
  | cons a rest ih => simp only [shiftRow, evalRow, evalRow_mul2Add, length_shiftRow, ih]

lemma evalRow_map_mul (s : ℤ) (cs : List ℤ) (u v : ℝ) :
    evalRow (cs.map (s * ·)) u v = (s : ℝ) * evalRow cs u v := by
  induction cs with
  | nil => simp [evalRow]
  | cons a rest ih => simp only [List.map_cons, evalRow, List.length_map, ih, Int.cast_mul]; ring

def shift01Aux (scale : ℤ) : SrForm → SrForm
  | [] => []
  | row :: rest => (shiftRow row).map (scale * ·) :: shift01Aux (2 * scale) rest

def shift01 (f : SrForm) : SrForm := shift01Aux 1 f

lemma evalForm_shift01Aux (scale : ℤ) (f : SrForm) (u v w : ℝ) :
    evalForm (shift01Aux scale f) u v w = (scale : ℝ) * evalForm f (2 * u + v) v (2 * w) := by
  induction f generalizing scale with
  | nil => simp [shift01Aux, evalForm]
  | cons row rest ih =>
    simp only [shift01Aux, evalForm, evalRow_map_mul, evalRow_shiftRow, ih, Int.cast_mul,
      Int.cast_ofNat]; ring

lemma evalForm_shift01 (f : SrForm) (u v w : ℝ) :
    evalForm (shift01 f) u v w = evalForm f (2 * u + v) v (2 * w) := by
  simpa [shift01] using evalForm_shift01Aux 1 f u v w

lemma srIsTri_shift01Aux (scale : ℤ) : ∀ (d : ℕ) (f : SrForm), srIsTri d f →
    srIsTri d (shift01Aux scale f)
  | 0, [r], ⟨_, hlen⟩ => by
    refine ⟨rfl, fun c hc => ?_⟩
    have hc0 : c = 0 := by simpa [shift01Aux] using hc
    subst hc0; simpa [shift01Aux, length_shiftRow] using hlen 0 (by simp)
  | d + 1, row :: rest, h => by
    obtain ⟨hr0, hrest⟩ := srIsTri_tail h
    have ih := srIsTri_shift01Aux (2 * scale) d rest hrest
    refine ⟨by simpa [shift01Aux] using ih.1, fun c hc => ?_⟩
    cases c with
    | zero => simpa [shift01Aux, length_shiftRow] using hr0
    | succ c' =>
      have hc' : c' < (shift01Aux (2 * scale) rest).length := by
        simpa [shift01Aux] using Nat.lt_of_succ_lt_succ hc
      simpa [shift01Aux, Nat.succ_sub_succ] using ih.2 c' hc'
  | _, [], ⟨hlen, _⟩ => by simp at hlen
  | 0, _ :: _ :: _, ⟨hlen, _⟩ => by simp at hlen

def swap01 (f : SrForm) : SrForm := f.map List.reverse

lemma evalRow_append (xs ys : List ℤ) (x y : ℝ) :
    evalRow (xs ++ ys) x y = y ^ ys.length * evalRow xs x y + x ^ xs.length * evalRow ys x y := by
  induction xs with
  | nil => simp [evalRow]
  | cons a rest ih =>
    simp only [List.cons_append, evalRow, List.length_append, List.length_cons, ih, pow_add, pow_succ]
    ring

lemma evalRow_reverse (row : List ℤ) (x y : ℝ) : evalRow row.reverse x y = evalRow row y x := by
  induction row with
  | nil => simp [evalRow]
  | cons a rest ih =>
    simp only [List.reverse_cons, evalRow_append, evalRow, List.length_singleton,
      List.length_reverse, List.length_nil, pow_zero, ih]; ring

lemma evalForm_swap01 (f : SrForm) (x y z : ℝ) : evalForm (swap01 f) x y z = evalForm f y x z := by
  induction f with
  | nil => rfl
  | cons row rest ih => simp only [swap01, List.map_cons, evalForm, evalRow_reverse] at ih ⊢; rw [ih]

lemma srIsTri_swap01 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (swap01 f) := by
  refine ⟨by simpa [swap01] using hf.1, fun c hc => ?_⟩
  simpa [swap01] using hf.2 c (by simpa [swap01] using hc)

def peelHeads : SrForm → List ℤ × SrForm
  | [] => ([], [])
  | [] :: rest => peelHeads rest
  | (a :: as) :: rest =>
    let p := peelHeads rest
    (a :: p.1, if as.isEmpty then p.2 else as :: p.2)

def transposeTri : ℕ → SrForm → SrForm
  | 0, _ => []
  | n + 1, f => let p := peelHeads f; p.1 :: transposeTri n p.2

/-- Swap `x ↔ z`: `evalForm (swap02 f) x y z = evalForm f z y x`. -/
def swap02 (f : SrForm) : SrForm := transposeTri f.length f

private lemma peelHeads_tri : ∀ (d : ℕ) (f : SrForm), srIsTri d f →
    (peelHeads f).1.length = d + 1 ∧
    (d = 0 → (peelHeads f).2 = []) ∧
    (∀ d', d = d' + 1 → srIsTri d' (peelHeads f).2) ∧
    ∀ x y z : ℝ,
      evalForm f z y x = evalRow (peelHeads f).1 x y + z * evalForm (peelHeads f).2 z y x
  | 0, [r], ⟨_, hrows⟩ => by
    rcases List.length_eq_one_iff.mp (hrows 0 (by simp)) with ⟨a, rfl⟩
    refine ⟨rfl, fun _ => rfl, fun _ h => by omega, fun x y z => ?_⟩
    simp [peelHeads, evalForm, evalRow]
  | d + 1, row :: rest, h => by
    obtain ⟨hr0, hrest⟩ := srIsTri_tail h
    obtain ⟨a, as, rfl⟩ : ∃ a as, row = a :: as := by cases row <;> simp at hr0; exact ⟨_, _, rfl⟩
    have has_len : as.length = d + 1 := by simpa using hr0
    have has_ne : as.isEmpty = false := by cases as <;> simp at has_len ⊢
    obtain ⟨ih_len, ih_z, ih_s, ih_ev⟩ := peelHeads_tri d rest hrest
    refine ⟨by simp [peelHeads, ih_len], fun h0 => by omega, fun d' hd' => ?_, fun x y z => ?_⟩
    · have hdd : d' = d := by omega
      subst hdd
      simp only [peelHeads, has_ne, Bool.false_eq_true, ↓reduceIte]
      cases d' with
      | zero =>
        rw [ih_z rfl]
        refine ⟨rfl, fun c hc => ?_⟩
        have hc0 : c = 0 := by simpa using hc
        subst hc0; simpa using has_len
      | succ d0 =>
        have htri := ih_s d0 rfl
        refine ⟨by simpa using htri.1, fun c hc => ?_⟩
        cases c with
        | zero => simpa using has_len
        | succ c' =>
          have hc' : c' < (peelHeads rest).2.length := by simpa using Nat.lt_of_succ_lt_succ hc
          simpa [Nat.succ_sub_succ] using htri.2 c' hc'
    · simp only [peelHeads, has_ne, Bool.false_eq_true, ↓reduceIte, evalForm, evalRow,
        ih_len, has_len]
      rw [ih_ev x y z]; ring
  | _, [], ⟨hlen, _⟩ => by simp at hlen
  | 0, _ :: _ :: _, ⟨hlen, _⟩ => by simp at hlen

private lemma transposeTri_sound : ∀ (d : ℕ) (f : SrForm), srIsTri d f →
    srIsTri d (transposeTri (d + 1) f) ∧
    ∀ x y z : ℝ, evalForm (transposeTri (d + 1) f) x y z = evalForm f z y x
  | 0, f, hf => by
    obtain ⟨hl, hz, _, hev⟩ := peelHeads_tri 0 f hf
    refine ⟨⟨rfl, fun c hc => ?_⟩, fun x y z => ?_⟩
    · have hc0 : c = 0 := by simpa [transposeTri] using hc
      subst hc0; simpa [transposeTri] using hl
    · simp only [transposeTri, evalForm]
      have := hev x y z; simp only [hz rfl, evalForm, mul_zero, add_zero] at this
      linarith
  | d + 1, f, hf => by
    obtain ⟨hl, _, hs, hev⟩ := peelHeads_tri (d + 1) f hf
    obtain ⟨ih_tri, ih_ev⟩ := transposeTri_sound d (peelHeads f).2 (hs d rfl)
    refine ⟨⟨by simpa [transposeTri] using ih_tri.1, fun c hc => ?_⟩, fun x y z => ?_⟩
    · cases c with
      | zero => simpa [transposeTri] using hl
      | succ c' =>
        have hc' : c' < (transposeTri (d + 1) (peelHeads f).2).length := by
          simpa [transposeTri] using Nat.lt_of_succ_lt_succ hc
        simpa [transposeTri, Nat.succ_sub_succ] using ih_tri.2 c' hc'
    · change evalRow (peelHeads f).1 x y + z * evalForm (transposeTri (d + 1) (peelHeads f).2) x y z = _
      rw [ih_ev x y z, hev x y z]

lemma srIsTri_swap02 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (swap02 f) := by
  unfold swap02; rw [hf.1]; exact (transposeTri_sound d f hf).1

lemma evalForm_swap02 {d : ℕ} {f : SrForm} (hf : srIsTri d f) (x y z : ℝ) :
    evalForm (swap02 f) x y z = evalForm f z y x := by
  unfold swap02; rw [hf.1]; exact (transposeTri_sound d f hf).2 x y z

/-- Cyclic permutation `(x, y, z) ↦ (y, z, x)`. -/
def cyc (f : SrForm) : SrForm := swap02 (swap01 f)

lemma srIsTri_cyc {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (cyc f) :=
  srIsTri_swap02 (srIsTri_swap01 hf)

lemma evalForm_cyc {d : ℕ} {f : SrForm} (hf : srIsTri d f) (x y z : ℝ) :
    evalForm (cyc f) x y z = evalForm f y z x := by
  rw [cyc, evalForm_swap02 (srIsTri_swap01 hf), evalForm_swap01]

def split01 (f : SrForm) : SrForm := shift01 f
def split10 (f : SrForm) : SrForm := swap01 (shift01 (swap01 f))
def split12 (f : SrForm) : SrForm := cyc (shift01 (cyc (cyc f)))
def split21 (f : SrForm) : SrForm := cyc (split10 (cyc (cyc f)))
def split20 (f : SrForm) : SrForm := cyc (cyc (shift01 (cyc f)))
def split02 (f : SrForm) : SrForm := cyc (cyc (split10 (cyc f)))

lemma srIsTri_split01 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (split01 f) :=
  srIsTri_shift01Aux 1 d f hf
lemma srIsTri_split10 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (split10 f) :=
  srIsTri_swap01 (srIsTri_shift01Aux 1 d _ (srIsTri_swap01 hf))
lemma srIsTri_split12 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (split12 f) :=
  srIsTri_cyc (srIsTri_shift01Aux 1 d _ (srIsTri_cyc (srIsTri_cyc hf)))
lemma srIsTri_split21 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (split21 f) :=
  srIsTri_cyc (srIsTri_split10 (srIsTri_cyc (srIsTri_cyc hf)))
lemma srIsTri_split20 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (split20 f) :=
  srIsTri_cyc (srIsTri_cyc (srIsTri_shift01Aux 1 d _ (srIsTri_cyc hf)))
lemma srIsTri_split02 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (split02 f) :=
  srIsTri_cyc (srIsTri_cyc (srIsTri_split10 (srIsTri_cyc hf)))

lemma evalForm_split01 (f : SrForm) (x y z : ℝ) :
    evalForm (split01 f) x y z = evalForm f (2 * x + y) y (2 * z) := evalForm_shift01 f x y z

lemma evalForm_split10 (f : SrForm) (x y z : ℝ) :
    evalForm (split10 f) x y z = evalForm f x (2 * y + x) (2 * z) := by
  rw [split10, evalForm_swap01, evalForm_shift01, evalForm_swap01]

lemma srIsTri_shift01 {d : ℕ} {f : SrForm} (hf : srIsTri d f) : srIsTri d (shift01 f) :=
  srIsTri_shift01Aux 1 d f hf

lemma evalForm_split12 {d : ℕ} {f : SrForm} (hf : srIsTri d f) (x y z : ℝ) :
    evalForm (split12 f) x y z = evalForm f (2 * x) (2 * y + z) z := by
  rw [split12, evalForm_cyc (srIsTri_shift01 (srIsTri_cyc (srIsTri_cyc hf))),
    evalForm_shift01, evalForm_cyc (srIsTri_cyc hf), evalForm_cyc hf]

lemma evalForm_split21 {d : ℕ} {f : SrForm} (hf : srIsTri d f) (x y z : ℝ) :
    evalForm (split21 f) x y z = evalForm f (2 * x) y (2 * z + y) := by
  rw [split21, evalForm_cyc (srIsTri_split10 (srIsTri_cyc (srIsTri_cyc hf))),
    evalForm_split10, evalForm_cyc (srIsTri_cyc hf), evalForm_cyc hf]

lemma evalForm_split20 {d : ℕ} {f : SrForm} (hf : srIsTri d f) (x y z : ℝ) :
    evalForm (split20 f) x y z = evalForm f x (2 * y) (2 * z + x) := by
  rw [split20, evalForm_cyc (srIsTri_cyc (srIsTri_shift01 (srIsTri_cyc hf))),
    evalForm_cyc (srIsTri_shift01 (srIsTri_cyc hf)), evalForm_shift01, evalForm_cyc hf]

lemma evalForm_split02 {d : ℕ} {f : SrForm} (hf : srIsTri d f) (x y z : ℝ) :
    evalForm (split02 f) x y z = evalForm f (2 * x + z) (2 * y) z := by
  rw [split02, evalForm_cyc (srIsTri_cyc (srIsTri_split10 (srIsTri_cyc hf))),
    evalForm_cyc (srIsTri_split10 (srIsTri_cyc hf)), evalForm_split10, evalForm_cyc hf]

/-! ### Nonnegativity & Convex-Combination Simplex-Ratio Enclosure -/

def allNonnegForm (f : SrForm) : Bool :=
  f.all fun row => row.all fun a => decide (0 ≤ a)

lemma evalRow_nonneg {row : List ℤ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ a ∈ row, (0 : ℤ) ≤ a) : 0 ≤ evalRow row x y := by
  induction row with
  | nil => simp [evalRow]
  | cons a rest ih =>
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    simp only [evalRow]; positivity

lemma evalForm_nonneg {f : SrForm} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : allNonnegForm f = true) : 0 ≤ evalForm f x y z := by
  simp only [allNonnegForm, List.all_eq_true, decide_eq_true_eq] at h
  induction f with
  | nil => simp [evalForm]
  | cons row rest ih =>
    have h1 := evalRow_nonneg hx hy (h row (by simp))
    have h2 := ih (fun r hr => h r (by simp [hr]))
    simp only [evalForm]; positivity

lemma evalRow_pos {row : List ℤ} {x y : ℝ} (hne : row ≠ []) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x + y) (h : ∀ a ∈ row, (0 : ℤ) < a) : 0 < evalRow row x y := by
  induction row with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    simp only [evalRow]
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h a (by simp)
    cases rest with
    | nil => simpa [evalRow] using ha
    | cons b rest' =>
      have hr_nn : 0 ≤ evalRow (b :: rest') x y :=
        evalRow_nonneg hx hy (fun c hc => le_of_lt (h c (by simp [hc])))
      rcases eq_or_lt_of_le hy with rfl | hypos
      · have hxpos : 0 < x := by linarith
        have hr_pos := ih (by simp) (fun c hc => h c (by simp [hc]))
        have h0 : (0 : ℝ) ^ (b :: rest').length = 0 := zero_pow (by simp)
        rw [h0, mul_zero, zero_add]; exact mul_pos hxpos hr_pos
      · have hterm : 0 < (a : ℝ) * y ^ (b :: rest').length := mul_pos ha (pow_pos hypos _)
        nlinarith [mul_nonneg hx hr_nn]

lemma evalForm_pos : ∀ (d : ℕ) (f : SrForm), srIsTri d f →
    ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 < x + y + z →
    (∀ row ∈ f, ∀ a ∈ row, (0 : ℤ) < a) → 0 < evalForm f x y z
  | 0, [r], ⟨_, hrows⟩, _, _, _, _, _, _, _, hpos => by
    rcases List.length_eq_one_iff.mp (hrows 0 (by simp)) with ⟨a, rfl⟩
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hpos [a] (by simp) a (by simp)
    simpa [evalForm, evalRow] using ha
  | d + 1, row :: rest, h, x, y, z, hx, hy, hz, hxyz, hpos => by
    obtain ⟨hr0, hrest⟩ := srIsTri_tail h
    have hr_nn : 0 ≤ evalRow row x y := evalRow_nonneg hx hy (fun a ha => le_of_lt (hpos row (by simp) a ha))
    have hrest_nn : 0 ≤ evalForm rest x y z := by
      apply evalForm_nonneg hx hy hz
      simp only [allNonnegForm, List.all_eq_true, decide_eq_true_eq]
      exact fun r hr a ha => le_of_lt (hpos r (by simp [hr]) a ha)
    simp only [evalForm]
    rcases eq_or_lt_of_le (show 0 ≤ x + y by linarith) with hxy0 | hxypos
    · have hzpos : 0 < z := by linarith
      have hrest_pos := evalForm_pos d rest hrest hx hy hz hxyz (fun r hr => hpos r (by simp [hr]))
      nlinarith [mul_pos hzpos hrest_pos]
    · have hr_ne : row ≠ [] := by intro h0; simp [h0] at hr0
      have hr_pos := evalRow_pos hr_ne hx hy hxypos (hpos row (by simp))
      nlinarith [mul_nonneg hz hrest_nn]
  | _, [], ⟨hlen, _⟩, _, _, _, _, _, _, _, _ => by simp at hlen
  | 0, _ :: _ :: _, ⟨hlen, _⟩, _, _, _, _, _, _, _, _ => by simp at hlen

def srBoundRow (num den : List ℤ) (acc : Option SrIval) : Option SrIval :=
  match num, den with
  | [], [] => acc
  | a :: as, b :: bs =>
    if 0 < b then
      let lo := srFloorDiv (srTick * a) b; let hi := srCeilDiv (srTick * a) b
      srBoundRow as bs (some (match acc with | none => ⟨lo, hi⟩ | some I => ⟨min I.lo lo, max I.hi hi⟩))
    else none
  | _, _ => none

def srBoundForm (num den : SrForm) (acc : Option SrIval) : Option SrIval :=
  match num, den with
  | [], [] => acc
  | nr :: nrs, dr :: drs =>
    match srBoundRow nr dr acc with
    | none => none
    | some I => srBoundForm nrs drs (some I)
  | _, _ => none

def srBoundRatio (num den : SrForm) : Option SrIval := srBoundForm num den none

private lemma srBoundRow_len : ∀ (num den : List ℤ) (acc : Option SrIval) (I : SrIval),
    srBoundRow num den acc = some I → num.length = den.length
  | [], [], _, _, _ => rfl
  | _ :: as, b :: bs, acc, I, h => by
    simp only [srBoundRow] at h; split_ifs at h
    exact congrArg Nat.succ (srBoundRow_len as bs _ I h)
  | [], _ :: _, _, _, h => by simp [srBoundRow] at h
  | _ :: _, [], _, _, h => by simp [srBoundRow] at h

private lemma srBoundRow_spec : ∀ (num den : List ℤ) (acc : Option SrIval) (I : SrIval),
    srBoundRow num den acc = some I →
    (∀ J, acc = some J → I.lo ≤ J.lo ∧ J.hi ≤ I.hi) ∧
    (∀ b ∈ den, (0 : ℤ) < b) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (I.lo : ℝ) * evalRow den x y ≤ (srTick : ℝ) * evalRow num x y ∧
      (srTick : ℝ) * evalRow num x y ≤ (I.hi : ℝ) * evalRow den x y)
  | [], [], acc, I, h => by
    simp only [srBoundRow] at h
    refine ⟨fun J hJ => by rw [hJ] at h; injection h with hI; subst hI; exact ⟨le_rfl, le_rfl⟩,
      ⟨fun _ hb => by simp at hb, fun _ _ _ _ => by simp [evalRow]⟩⟩
  | a :: as, b :: bs, acc, I, h => by
    simp only [srBoundRow] at h
    by_cases hb : 0 < b
    · simp only [hb, ↓reduceIte] at h
      let lo := srFloorDiv (srTick * a) b; let hi := srCeilDiv (srTick * a) b
      have ih := srBoundRow_spec as bs _ I h
      obtain ⟨hJlo, hJhi⟩ := ih.1 _ rfl
      have hlo_le : I.lo ≤ lo := by cases acc <;> [exact hJlo; exact hJlo.trans (min_le_right _ _)]
      have hhi_ge : hi ≤ I.hi := by cases acc <;> [exact hJhi; exact (le_max_right _ _).trans hJhi]
      have hlen := srBoundRow_len as bs _ I h
      refine ⟨fun K hK => by subst hK; exact ⟨hJlo.trans (min_le_left _ _), (le_max_left _ _).trans hJhi⟩,
        fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact hb; exact ih.2.1 c hc,
        fun x y hx hy => ?_⟩
      obtain ⟨hr1, hr2⟩ := ih.2.2 x y hx hy
      have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      have h1 : (I.lo : ℝ) * (b : ℝ) ≤ (srTick : ℝ) * (a : ℝ) := by
        have hfl := srFloorDiv_mul_le (srTick * a) b hb; push_cast at hfl
        have : (I.lo : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo_le
        nlinarith
      have h2 : (srTick : ℝ) * (a : ℝ) ≤ (I.hi : ℝ) * (b : ℝ) := by
        have hcl := le_srCeilDiv_mul (srTick * a) b hb; push_cast at hcl
        have : (hi : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hhi_ge
        nlinarith
      simp only [evalRow, hlen]
      have hy_nn : 0 ≤ y ^ bs.length := pow_nonneg hy _
      constructor <;> nlinarith
    · simp [hb] at h
  | [], _ :: _, _, _, h => by simp [srBoundRow] at h
  | _ :: _, [], _, _, h => by simp [srBoundRow] at h

private lemma srBoundForm_spec : ∀ (num den : SrForm) (acc : Option SrIval) (I : SrIval),
    srBoundForm num den acc = some I →
    (∀ J, acc = some J → I.lo ≤ J.lo ∧ J.hi ≤ I.hi) ∧
    (∀ row ∈ den, ∀ b ∈ row, (0 : ℤ) < b) ∧
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (I.lo : ℝ) * evalForm den x y z ≤ (srTick : ℝ) * evalForm num x y z ∧
      (srTick : ℝ) * evalForm num x y z ≤ (I.hi : ℝ) * evalForm den x y z)
  | [], [], acc, I, h => by
    simp only [srBoundForm] at h
    refine ⟨fun J hJ => by rw [hJ] at h; injection h with hI; subst hI; exact ⟨le_rfl, le_rfl⟩,
      ⟨fun _ hr => by simp at hr, fun _ _ _ _ _ _ => by simp [evalForm]⟩⟩
  | nr :: nrs, dr :: drs, acc, I, h => by
    simp only [srBoundForm] at h
    cases hrow : srBoundRow nr dr acc with
    | none => rw [hrow] at h; cases h
    | some J =>
      rw [hrow] at h
      have h1 := srBoundRow_spec nr dr acc J hrow
      have h2 := srBoundForm_spec nrs drs (some J) I h
      obtain ⟨hJlo, hJhi⟩ := h2.1 J rfl
      refine ⟨fun K hK => by obtain ⟨a, b⟩ := h1.1 K hK; exact ⟨hJlo.trans a, b.trans hJhi⟩,
        fun r hr => by rcases List.mem_cons.mp hr with rfl | hr; exact h1.2.1; exact h2.2.1 r hr,
        fun x y z hx hy hz => ?_⟩
      obtain ⟨ha1, ha2⟩ := h1.2.2 x y hx hy
      obtain ⟨hb1, hb2⟩ := h2.2.2 x y z hx hy hz
      have hdr_nn : 0 ≤ evalRow dr x y := evalRow_nonneg hx hy (fun b hb => le_of_lt (h1.2.1 b hb))
      have hIlo : (I.lo : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hJlo
      have hIhi : (J.hi : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hJhi
      simp only [evalForm]; constructor <;> nlinarith
  | [], _ :: _, _, _, h => by simp [srBoundForm] at h
  | _ :: _, [], _, _, h => by simp [srBoundForm] at h

theorem srBoundRatio_sound {d : ℕ} {num den : SrForm} {I : SrIval}
    (hden : srIsTri d den) (hbd : srBoundRatio num den = some I)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hpos : 0 < x + y + z) :
    0 < evalForm den x y z ∧ I.mem (evalForm num x y z / evalForm den x y z) := by
  have hspec := srBoundForm_spec num den none I hbd
  have hdpos : 0 < evalForm den x y z := evalForm_pos d den hden hx hy hz hpos hspec.2.1
  obtain ⟨h1, h2⟩ := hspec.2.2 x y z hx hy hz
  refine ⟨hdpos, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]; linarith

end Modular
end APSPResearch
