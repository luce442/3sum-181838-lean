/-
  A separate short-word program for every diagonal equality query.
  Arbitrary targets are part of the input. A query need not ask about a
  minimum, so this theorem also applies to modular filtering of long keys.
-/
import Submission.MinPlusLocal.Statement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open scoped Classical
open EndStatement Boost MinPlusAccess MinPlusLayout MinPlusTime MinPlusFlat
namespace MinPlusBatch

/-- Two source columns and two targets per input record. All answers use
    the first entry of the same three-word output format as convolution. -/
def Service (e : ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (T : ℕ → ℕ) (C : ℝ),
    0 < b ∧ 0 < C ∧ (∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ C * (n : ℝ)^e) ∧
    ∀ (n : ℕ) (A B R : ℕ → ℤ),
      (∀ i < n, (A i).natAbs ≤ (4*n+2)^κ) →
      (∀ i < n, (B i).natAbs ≤ (4*n+2)^κ) →
      (∀ i < 2*n, (R i).natAbs ≤ (4*n+2)^κ) →
      ∀ W : ℕ, b*(n.log2+1) ≤ W →
        ∃ m : ℤ → BitVec W,
          exec P (T n) 0 (loadWords W ((n:ℤ)::List.ofFn (raw n A B R))) = some (true,m) ∧
          ∀ k < 2*n, (m (1+4*n+3*k : ℕ)).toInt = ((matching n A B R k).card : ℤ)

variable {κ n : ℕ}

def data (n : ℕ) (A B R : ℕ → ℤ)
    (a : ∀ i < n, (A i).natAbs ≤ (4*n+2)^κ)
    (b : ∀ i < n, (B i).natAbs ≤ (4*n+2)^κ)
    (t : ∀ i < 2*n, (R i).natAbs ≤ (4*n+2)^κ) : MinPlusResult.Problem κ where
  n := n
  data := raw n A B R
  mag := by
    intro i
    unfold raw
    split
    · apply a
      unfold index
      split <;> omega
    · split
      · apply b
        unfold index
        split <;> omega
      · apply t
        unfold index
        split <;> omega

def result (u : MinPlusResult.Problem κ) : MinPlusResult.Result u.n :=
  let v := MinPlusLayout.count u.data
  ⟨v,v,v⟩

theorem table {r : ℚ} (hr : 1 < r) (q : MinPlusLoop.BatchQueries r) (κ : ℕ) :
    Runs r (fun u : MinPlusResult.Problem κ => 4*u.n) (fun u => array u.data)
      (fun u => array (flat κ (result u))) := by
  let len := MinPlusResult.Problem.n (κ := κ)
  let x : Vector len := fun u => u.data
  let env := fun u => array (x u)
  have hx : Known (size len) env x := ⟨read_array Can.id,κ,fun z => z.1.mag z.2⟩
  have run := q len env x hx
  have triplet : Runs r (size len) env (fun u => (result u).table) :=
    run.parallel (run.parallel run)
  exact triplet.serial (linear hr (write_flat (n := len) κ result))

theorem count_bound (κ n : ℕ) (A B R : ℕ → ℤ) (k : ℕ) :
    (matching n A B R k).card ≤ MinPlusFlat.cap κ (4*n) := by
  have bound : n^2 ≤ (4*n+2)^2 := Nat.pow_le_pow_left (by omega) _
  have large : (4*n+2)^2 ≤ (4*n+2)^(κ+3) := Nat.pow_le_pow_right (by omega) (by omega)
  apply (Finset.card_le_univ _).trans
  simpa [pow_two,MinPlusFlat.cap] using bound.trans large

theorem compile {r : ℚ} (hr : 1 < r) (q : MinPlusLoop.BatchQueries r) :
    Service (r : ℝ) := by
  intro κ
  obtain ⟨P,b,T,time,works⟩ :=
    MinPlusWord.tables hr (id : MinPlusResult.Problem κ → _) result (table hr q κ)
  obtain ⟨C,pos,cost⟩ := MinPlusStatement.real_time (by linarith : 0 ≤ r) time
  refine ⟨P,b+1,T,C,by omega,pos,cost,?_⟩
  intro n A B R ha hb ht W hw
  let u := data n A B R ha hb ht
  have width := (Nat.mul_le_mul_right _ (Nat.le_succ b)).trans hw
  obtain ⟨m,halt,read⟩ := works u W width
  refine ⟨m,halt,?_⟩
  intro k hk
  let i : Fin (2*n) := ⟨k,hk⟩
  have eq : flat κ (result u) (offset i 0) = ((matching n A B R k).card : ℤ) :=
    (entries κ (result u) i).1.trans (MinPlusLayout.transfer A B R i)
  have fits : (flat κ (result u) (offset i 0)).natAbs ≤ MinPlusFlat.cap κ (4*n) := by
    rw [eq,Int.natAbs_natCast]
    exact count_bound κ n A B R k
  exact (read (offset i 0) fits).trans eq

end MinPlusBatch
#print axioms MinPlusBatch.table
#print axioms MinPlusBatch.count_bound
#print axioms MinPlusBatch.compile
