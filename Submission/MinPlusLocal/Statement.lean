/-
  Unpack the abstract problem and the rational-power cost convention.
  The only machine primitives occurring in WordTime are the original
  instruction interpreter and its initial memory loader.
-/
import Submission.MinPlusLocal.Meaning
import Submission.MinPlusLocal.WordRAM
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open EndStatement MinPlusMemory MinPlusMeaning
namespace MinPlusStatement

variable {n : ℕ}

/-- At offset 4*i we place A i, B i and two zero words. -/
def input (A B : Fin n → ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (4*n) =>
    let i : Fin n := ⟨j.val / 4,by omega⟩
    if j.val % 4 = 0 then A i else if j.val % 4 = 1 then B i else 0)

/-- A single program for each exponent κ of the input range.
    The time bound uses a real power of the actual sequence length n.
    In each run one final memory contains all three fields for every k. -/
def WordTime (e : ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (T : ℕ → ℕ) (C : ℝ),
    0 < b ∧ 0 < C ∧ (∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ C * (n : ℝ)^e) ∧
    ∀ (n : ℕ) (A B : Fin n → ℤ),
      (∀ i, (A i).natAbs ≤ n^κ) → (∀ j, (B j).natAbs ≤ n^κ) →
      ∀ W : ℕ, b * (n.log2 + 1) ≤ W →
      ∃ m : ℤ → BitVec W,
        exec P (T n) 0 (loadWords W ((n : ℤ) :: input A B)) = some (true,m) ∧
        ∀ k : ℕ, ∀ hk : k < 2*n-1,
          (m (1+4*n+3*k : ℕ)).toInt = best (A,B) k hk ∧
          (m (1+4*n+3*k+1 : ℕ)).toInt = least (A,B) k hk ∧
          (m (1+4*n+3*k+2 : ℕ)).toInt =
            ((winners (A,B) k (best (A,B) k hk)).card : ℤ)

theorem input_eq (A B : Fin n → ℤ) : words (A,B) = input A B := by
  unfold words input
  apply congrArg List.ofFn
  funext j
  have hi : j.val / 4 < n := by omega
  unfold MinPlusLayout.raw MinPlusLayout.index
  dsimp only
  split_ifs <;> first | rfl | omega | simp [series,hi]

theorem valid {κ : ℕ} (A B : Fin n → ℤ) (ha : ∀ i, (A i).natAbs ≤ n^κ)
    (hb : ∀ j, (B j).natAbs ≤ n^κ) : ∀ x ∈ words (A,B), x.natAbs ≤ n^κ := by
  rw [input_eq]
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  dsimp only
  split_ifs
  · apply ha
  · apply hb
  · simp

theorem real_time {T : ℕ → ℕ} {r : ℚ} (hr : 0 ≤ r) (h : BigO T r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ C * (n : ℝ)^(r : ℝ) := by
  obtain ⟨K,cost⟩ := h
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro n hn
  have hk : K ≤ (K+1)^r.den := by
    apply (Nat.le_succ K).trans
    simpa only [pow_one] using Nat.pow_le_pow_right (n := K+1) (by omega)
      (show 1 ≤ r.den from r.den_pos)
  have hpow : (T n : ℝ)^r.den ≤ (((K:ℝ)+1)*(n:ℝ)^(r:ℝ))^r.den := by
    rw [mul_pow,Boost.RAM.rational_power hr]
    exact_mod_cast (cost n hn).trans (Nat.mul_le_mul_right _ hk)
  exact le_of_not_gt (fun bad =>
    hpow.not_gt (pow_lt_pow_left₀ bad (by positivity) r.den_nz))

theorem unpack {r : ℚ} (hr : 0 ≤ r) (solved : convolution.SolvedInTime r) :
    WordTime (r : ℝ) := by
  intro κ
  obtain ⟨P,b,T,time,ok⟩ := solved κ
  obtain ⟨C,pos,cost⟩ := real_time hr time
  refine ⟨P,b+1,T,C,by omega,pos,cost,?_⟩
  intro n A B ha hb W hw
  have width := (Nat.mul_le_mul_right _ (Nat.le_succ b)).trans hw
  obtain ⟨verdict,m,halt,yes,outputs⟩ := ok n (A,B) (valid A B ha hb) W width
  have accept : verdict = true := yes.mpr trivial
  subst verdict
  change exec P (T n) 0 (loadWords W ((n:ℤ) :: words (A,B))) = some (true,m) at halt
  rw [input_eq] at halt
  refine ⟨m,halt,?_⟩
  intro k hk
  have len : (convolution.input (n := n) (A,B)).length = 4*n := by
    simp [convolution,words]
  simpa only [len,Nat.add_assoc] using
    (canonical (A,B) _ outputs k hk)

end MinPlusStatement
#print axioms MinPlusStatement.input_eq
#print axioms MinPlusStatement.real_time
#print axioms MinPlusStatement.unpack
