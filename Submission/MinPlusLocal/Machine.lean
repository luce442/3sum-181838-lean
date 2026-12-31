/-
  Full word RAM output proof. This is the same EndStatement.exec as in
  the upstream problem, with a different program suffix and array specification.
  SPDX-License-Identifier: Apache-2.0

  Simulation structure adapted from Tao He's compiler (Copyright 2026,
  Apache-2.0). The program writes all results before accepting.
-/
import Submission.MinPlusLocal.Memory
import Submission.Boost.Compiler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Boost Boost.RAM EndStatement MinPlusArrays MinPlusResult MinPlusAccess
open MinPlusFlat MinPlusMemory MinPlusHeader
namespace MinPlusMachine

def launch (d : ℕ) (p : Cmd) : List Instr :=
  header (d+1) ++ ((p ;;ₘ MinPlusCopy.send).code (header (d+1)).length ++ [.accept])

def need (d k N t : ℕ) : ℕ := d+1+8 + (fuel N t k + (21*N+9)) + 1

theorem enough (d k N t : ℕ) (ht : N < t) : need d k N t ≤ duration d (k+5) N t := by
  have bump := fuel_bump N t k
  have large : t+1 ≤ fuel N t k :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  unfold need duration
  omega

theorem room_for_output (d κ N : ℕ) :
    7*N+1 ≤ block N (d+κ+4) ∧ MinPlusFlat.cap κ N ≤ block N (d+κ+4) := by
  unfold block MinPlusFlat.cap
  constructor
  · have cube : 7*N+1 ≤ (N+2)^3 := by
      nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^2)]
    exact cube.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact Nat.pow_le_pow_right (by omega) (by omega)

variable {d k t W T κ : ℕ} {p : Cmd}

/-- The output cells of a complete successful execution contain the
    required signed values in order. -/
theorem run (u : MinPlusResult.Problem κ) (y : Result u.n)
    (hw : 0 < W)
    (space : block (4*u.n) d + 1 + T*block (4*u.n) d ≤ 2^(W-1))
    (wide : MinPlusFlat.cap κ (4*u.n) ≤ block (4*u.n) d)
    (roomOut : 7*(4*u.n)+1 ≤ block (4*u.n) d)
    (budget : need d k (4*u.n) t ≤ T)
    (eval : Eval (block (4*u.n) d) (4*u.n) 0 (array u.data) (array (flat κ y))
      p (fuel (4*u.n) t k)) :
    ∃ m : Memory W, exec (launch d p) T 0 (loadWords W ((u.n:ℤ)::List.ofFn u.data)) =
        some (true,m) ∧
      ∀ j, (flat κ y j).natAbs ≤ MinPlusFlat.cap κ (4*u.n) →
        (m (1+4*u.n+j.val : ℕ)).toInt = flat κ y j := by
  let N := 4*u.n
  let B := block N d
  let P := launch d p
  have whole : At P 0 P := ⟨[],[],rfl,by simp⟩
  have at0 : At P 0 (header (d+1) ++
      ((p ;;ₘ MinPlusCopy.send).code (header (d+1)).length ++ [.accept])) := whole
  have code := at0.right
  rw [Nat.zero_add] at code
  have terminal := code.right
  rw [Cmd.length] at terminal
  have start := header_run (physical u) u.n W rfl at0.left
  have hN : (physical u).n ≤ B := by
    change 4*u.n ≤ block (4*u.n) d
    omega
  obtain ⟨z,core,frame,table⟩ :=
    eval (initial_good (physical u) hN) (initial_rep (physical u) B)
  obtain ⟨v,copy,read⟩ := deliver u y roomOut frame table
  have final := core.seq copy
  change B+1 + T*B ≤ 2^(W-1) at space
  change d+1+8 + (fuel N t k + (21*N+9)) + 1 ≤ T at budget
  have fits : (initial B (physical u)).hp + (fuel N t k + (21*N+9))*B ≤ 2^(W-1) :=
    room space (by omega)
  have enoughWords : 1 ≤ B := by
    change 7*N+1 ≤ B at roomOut
    omega
  have simulated := final.sim hw (show B < _ by omega)
    (enoughWords.trans_lt (by omega)) fits code.left
  obtain ⟨c,hc,he⟩ := start.trans simulated
  have bound : c+1 ≤ T := by
    change c ≤ d+1+8 + (fuel N t k + (21*N+9)) at hc
    omega
  refine ⟨pack B W v,?_,?_⟩
  · have endrun : exec P (T-c-1+1) ((header (d+1)).length+(p ;;ₘ MinPlusCopy.send).span)
        (pack B W v) = some (true,pack B W v) := by
      rw [exec,terminal.get]
    rw [show T=c+(T-c-1+1) by omega]
    exact (he _).trans endrun
  · intro j hj
    rw [Nat.add_comm 1]
    change (BitVec.ofInt W (v.mem (4*u.n+1+j.val))).toInt = _
    rw [read]
    exact RAM.signed hw (hj.trans_lt (wide.trans_lt (by change B < _; omega)))

end MinPlusMachine

#print axioms MinPlusMachine.run
