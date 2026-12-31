/-
  Core arithmetic for the two Min-Plus reductions. Only Lean's standard
  distribution is required. No complexity theorem is assumed in this file.
-/
import Std
set_option autoImplicit false
namespace MinPlusCore

/-- A fixed diagonal's minimum, with no assumptions on how it was computed. -/
def Minimum {ι : Type} (f : ι → Int) (m : Int) : Prop :=
  (∀ i, m ≤ f i) ∧ ∃ i, f i = m

theorem unique {ι : Type} {f : ι → Int} {m m' : Int}
    (a : Minimum f m) (b : Minimum f m') : m = m' := by
  obtain ⟨i, hi⟩ := a.2
  obtain ⟨j, hj⟩ := b.2
  have l := a.1 j
  have r := b.1 i
  omega

/-- Only three answers are possible after appending two input bits. -/
theorem bit_step {ι : Type} (old new : ι → Int) (d : Int)
    (hmin : Minimum old d)
    (bits : ∀ i, 2 * old i ≤ new i ∧ new i ≤ 2 * old i + 2) :
    (∀ i, 2 * d ≤ new i) ∧
    ((∃ i, new i = 2 * d) → Minimum new (2 * d)) ∧
    ((¬ ∃ i, new i = 2 * d) →
      (∀ i, 2 * d + 1 ≤ new i) ∧
      ((∃ i, new i = 2 * d + 1) → Minimum new (2 * d + 1)) ∧
      ((¬ ∃ i, new i = 2 * d + 1) → Minimum new (2 * d + 2))) := by
  have low (i : ι) : 2*d ≤ new i := by
    have := hmin.1 i
    have := (bits i).1
    omega
  refine ⟨low, fun h => ⟨low, h⟩, fun failed => ?_⟩
  have next (i : ι) : 2*d+1 ≤ new i := by
    have ne : new i ≠ 2*d := fun h => failed ⟨i, h⟩
    have := low i
    omega
  refine ⟨next, fun h => ⟨next, h⟩, fun failed' => ?_⟩
  have last (i : ι) : 2*d+2 ≤ new i := by
    have ne : new i ≠ 2*d+1 := fun h => failed' ⟨i, h⟩
    have := next i
    omega
  obtain ⟨i, hi⟩ := hmin.2
  refine ⟨last, i, ?_⟩
  have := last i
  have := (bits i).2
  omega

theorem one_bit (a b e f : Int) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    2*(a+b) ≤ (2*a+e)+(2*b+f) ∧ (2*a+e)+(2*b+f) ≤ 2*(a+b)+2 := by
  omega

/-- A Boolean response is only needed at a certified lower bound. -/
def refineValue (d : Int) (ask : Int → Bool) : Int :=
  if ask (2*d) then 2*d else if ask (2*d+1) then 2*d+1 else 2*d+2

theorem refine_correct {ι : Type} (old new : ι → Int) (d : Int) (ask : Int → Bool)
    (h : Minimum old d)
    (hb : ∀ i, 2 * old i ≤ new i ∧ new i ≤ 2 * old i + 2)
    (ok : ∀ t, (∀ i, t ≤ new i) → (ask t = true ↔ ∃ i, new i = t)) :
    Minimum new (refineValue d ask) := by
  obtain ⟨low, first, rest⟩ := bit_step old new d h hb
  unfold refineValue
  split
  · exact first ((ok _ low).mp ‹_›)
  · rename_i miss
    obtain ⟨low', second, last⟩ := rest (mt (ok _ low).mpr miss)
    split
    · exact second ((ok _ low').mp ‹_›)
    · exact last (mt (ok _ low').mpr ‹_›)

def scanBits (ask : Nat → Int → Bool) : Nat → Int
  | 0 => 0
  | m+1 => refineValue (scanBits ask m) (ask m)

/-- Correctness after any number of prefix extensions, even if the actual
    minimizing pair changes at every step. -/
theorem scan_correct {ι : Type} (i0 : ι) (score : Nat → ι → Int)
    (ask : Nat → Int → Bool) (start : ∀ i, score 0 i = 0)
    (step : ∀ m i, 2*score m i ≤ score (m+1) i ∧ score (m+1) i ≤ 2*score m i+2)
    (ok : ∀ m t, (∀ i, t ≤ score (m+1) i) → (ask m t = true ↔ ∃ i, score (m+1) i = t)) :
    ∀ m, Minimum (score m) (scanBits ask m) := by
  intro m
  induction m with
  | zero =>
    simp only [scanBits]
    exact ⟨fun i => Int.le_of_eq (start i).symm, i0, start i0⟩
  | succ m ih => exact refine_correct _ _ _ _ ih (step m) (ok m)

/-- Elementwise nonnegative differences have zero sum exactly when all vanish. -/
theorem zero_slack (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  have nonneg (ys : List Int) (good : ∀ x ∈ ys, 0 ≤ x) : 0 ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at *
      have := ih good.2
      omega
  induction l with
  | nil => simp
  | cons y ys ih =>
    have gy := h y (by simp)
    have gt : ∀ x ∈ ys, 0 ≤ x := fun x hx => h x (by simp [hx])
    have := nonneg ys gt
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp, ← ih gt]
    omega

/-- Quotient and remainder enforce both index and value equality.
    This is stated on Int, so the cost keys may have either sign. -/
theorem keys (a b t i j k m : Int) (pos : 0 < m)
    (lo : 0 ≤ i+j) (hi : i+j < m) (lk : 0 ≤ k) (hk : k < m) :
    (m*a+i) + (m*b+j) = m*t+k ↔ (i+j=k ∧ a+b=t) := by
  rw [show m*a+i+(m*b+j) = m*(a+b)+(i+j) by
        rw [Int.mul_add]; omega]
  constructor
  · intro h
    have e : a+b=t := by
      rcases Int.lt_trichotomy (a+b) t with less | eq | more
      · have hle := Int.mul_le_mul_of_nonneg_left (show a+b+1 ≤ t by omega) (show 0 ≤ m by omega)
        rw [Int.mul_add, Int.mul_one] at hle
        omega
      · exact eq
      · have hle := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ a+b by omega) (show 0 ≤ m by omega)
        rw [Int.mul_add, Int.mul_one] at hle
        omega
    rw [e] at h
    exact ⟨by omega, e⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]

theorem tie_order (a b i j m : Int) (pos : 0 < m)
    (li : 0 ≤ i) (hi : i < m) (lj : 0 ≤ j) (hj : j < m) :
    m*a+i ≤ m*b+j ↔ a < b ∨ (a = b ∧ i ≤ j) := by
  rcases Int.lt_trichotomy a b with h|h|h
  · have hle := Int.mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) (show 0 ≤ m by omega)
    rw [Int.mul_add, Int.mul_one] at hle
    omega
  · subst b
    omega
  · have hle := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) (show 0 ≤ m by omega)
    rw [Int.mul_add, Int.mul_one] at hle
    omega

/-- Block row p, internal position r, product column q, residue s. -/
def Address (d k i j : Nat) : Prop :=
  ∃ p r q s : Nat, p < d ∧ r < d ∧ q ≤ d ∧ s < d ∧
    i = p*d+r ∧ j+r = q*d+s ∧ k = (p+q)*d+s

theorem block_equivalence (n d k i j : Nat) (hd : 0 < d) (size : n ≤ d*d)
    (hi : i < n) (hj : j < n) : i+j=k ↔ Address d k i j := by
  constructor
  · intro hk
    let p := i/d
    let r := i%d
    let q := (j+r)/d
    let s := (j+r)%d
    have hp : p < d := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_lt_of_le hi size)
    have hr : r < d := Nat.mod_lt i hd
    have hq : q < d+1 := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hs : s < d := Nat.mod_lt (j+r) hd
    have h1 : i = p*d+r := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact (Nat.mod_add_div i d).symm
    have h2 : j+r = q*d+s := by
      rw [Nat.mul_comm, Nat.add_comm (d*q)]
      exact (Nat.mod_add_div (j+r) d).symm
    refine ⟨p,r,q,s,hp,hr,by omega,hs,h1,h2,?_⟩
    rw [Nat.add_mul]
    omega
  · rintro ⟨p,r,q,s,_,_,_,_,h1,h2,h3⟩
    rw [Nat.add_mul] at h3
    omega

/-- Coverage of every input pair implies the equality of diagonal minima. -/
theorem block_minimum (n d k : Nat) (hd : 0 < d) (size : n ≤ d*d)
    (A B : Nat → Int) (m : Int) :
    ((∀ i j, i < n → j < n → i+j=k → m ≤ A i+B j) ∧
      ∃ i j, i < n ∧ j < n ∧ i+j=k ∧ A i+B j=m) ↔
    ((∀ i j, i < n → j < n → Address d k i j → m ≤ A i+B j) ∧
      ∃ i j, i < n ∧ j < n ∧ Address d k i j ∧ A i+B j=m) := by
  constructor
  · rintro ⟨low, i,j,hi,hj,hk,he⟩
    exact ⟨fun u v hu hv h => low u v hu hv ((block_equivalence n d k u v hd size hu hv).mpr h),
      i,j,hi,hj,(block_equivalence n d k i j hd size hi hj).mp hk,he⟩
  · rintro ⟨low, i,j,hi,hj,hk,he⟩
    exact ⟨fun u v hu hv h => low u v hu hv ((block_equivalence n d k u v hd size hu hv).mp h),
      i,j,hi,hj,(block_equivalence n d k i j hd size hi hj).mpr hk,he⟩

end MinPlusCore

#print axioms MinPlusCore.block_minimum
#print axioms MinPlusCore.bit_step
#print axioms MinPlusCore.zero_slack
#print axioms MinPlusCore.keys
#print axioms MinPlusCore.tie_order
#print axioms MinPlusCore.scan_correct
