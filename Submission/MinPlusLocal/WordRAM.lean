/-
  A single word RAM program per fixed input precision. All sizes use the
  original logical array length n, including W >= b * (log2 n + 1).
  SPDX-License-Identifier: Apache-2.0

  Time and width argument adapted from the output compiler of Tao He.
-/
import Submission.MinPlusLocal.Machine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
open Boost Boost.RAM EndStatement MinPlusArrays MinPlusResult MinPlusAccess
open MinPlusFlat MinPlusMemory MinPlusHeader MinPlusMachine
namespace MinPlusWord

theorem quadruple {T : ℕ → ℕ} {r : ℚ} (h : BigO T r) : BigO (fun i => T (4*i)) r := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K*4^r.num.toNat,?_⟩
  intro n hn
  have g := hK (4*n) (by omega)
  rw [Nat.mul_pow,← Nat.mul_assoc] at g
  exact g

theorem log_quadruple (n : ℕ) : (4*n).log2 + 1 ≤ 3 * (n.log2 + 1) := by
  have h : 4*n < 2^(n.log2 + 1 + 2) := by
    rw [pow_add,show 2^2=(4:ℕ) by decide,Nat.mul_comm 4]
    apply Nat.mul_lt_mul_of_pos_right _ (by decide)
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hi := Nat.log_lt_of_lt_pow' (by omega) h
  rw [← Nat.log2_eq_log_two] at hi
  omega

/-- Shared compiler for full convolution and standalone equality counts.
    It applies to all four-word layouts, including nonzero input targets. -/
theorem tables {r : ℚ} {κ : ℕ} {I : Type} (hr : 1 < r)
    (u : I → MinPlusResult.Problem κ) (y : ∀ i, Result (u i).n)
    (compute : MinPlusTime.Runs r (fun i => 4*(u i).n)
      (fun i => array (u i).data) (fun i => array (flat κ (y i)))) :
    ∃ (P : List Instr) (b : ℕ) (T : ℕ → ℕ), BigO T r ∧
      ∀ (i : I) (W : ℕ), b*((u i).n.log2+1) ≤ W →
        ∃ m : Memory W, exec P (T (u i).n) 0
            (loadWords W (((u i).n:ℤ)::List.ofFn (u i).data)) = some (true,m) ∧
          ∀ j, (flat κ (y i) j).natAbs ≤ MinPlusFlat.cap κ (4*(u i).n) →
            (m (1+4*(u i).n+j.val : ℕ)).toInt = flat κ (y i) j := by
  obtain ⟨t,positive,⟨α,ha,har,C,hC⟩,program⟩ := compute
  obtain ⟨p,d,k,proof⟩ := realizes program 0
  let D := d+κ+4
  obtain ⟨T,hT,limit⟩ := time_bound (show 0 < r by linarith) ha har D (k+5) C
  obtain ⟨b,_,hb⟩ := space_width D hT
  refine ⟨launch D p,b*3,fun n => T (4*n),quadruple hT,?_⟩
  intro i W hw
  let n := (u i).n
  have width : b*((4*n).log2+1) ≤ W := by
    rw [Nat.mul_assoc] at hw
    exact (Nat.mul_le_mul_left b (log_quadruple n)).trans hw
  obtain ⟨pw,big⟩ := hb (4*n) W width
  have runtime := (enough D k (4*n) (t (4*n)) (positive (4*n))).trans
    (limit (4*n) (t (4*n)) (hC (4*n)))
  have hb' : (4*n+2)^d < block (4*n) D := by
    unfold block D
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have space := room_for_output d κ (4*n)
  exact MinPlusMachine.run (u i) (y i) pw big space.2 space.1 runtime
    (proof i (block (4*n) D) hb')

theorem compile {r : ℚ} (hr : 1 < r) (h : SolvesArrays r) :
    convolution.SolvedInTime r := by
  intro κ
  obtain ⟨y,ok,compute⟩ := emit hr h κ
  obtain ⟨P,b,T,time,works⟩ := tables hr (asProblem (κ := κ)) y compute
  refine ⟨P,b,T,time,?_⟩
  intro n x mag W hw
  let u := arrays κ x mag
  obtain ⟨m,halt,correct⟩ := works u W hw
  refine ⟨true,m,halt,by simp [convolution],?_⟩
  change Answer n (series x.1) (series x.2)
    (fun j => (m (1+(words x).length+j : ℕ)).toInt)
  rw [show (words x).length = 4*n by simp [words]]
  exact read_output u (y u) (ok u) _ correct

/-- Precise RAM reduction for arbitrary polynomially bounded signed inputs. -/
theorem reduce {r : ℚ} (hr : 1 < r) (query : MinPlusLoop.BatchQueries r) :
    convolution.SolvedInTime r := compile hr (MinPlusArrays.reduction hr query)

end MinPlusWord

#print axioms MinPlusWord.tables
#print axioms MinPlusWord.compile
#print axioms MinPlusWord.reduce
