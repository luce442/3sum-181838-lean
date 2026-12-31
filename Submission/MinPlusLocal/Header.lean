/-
  The physical input has n in slot zero and 4*n data words. Double the
  length twice before running the upstream initialization instructions.
  SPDX-License-Identifier: Apache-2.0

  seed2 and boot2 adapt the initialization proof of Tao He (Copyright
  2026, Apache-2.0) in Submission/Boost/CompBoot.lean. Their program
  counters are shifted by the two length instructions.
-/
import Submission.Boost.CompBoot

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Boost Boost.RAM EndStatement
namespace MinPlusHeader

variable {W pc κ k : ℕ} {P : List Instr}

def header (k : ℕ) : List Instr :=
  [.add 0 0 0] ++ ([.add 0 0 0] ++ boot k)

@[simp] theorem header_length (k : ℕ) : (header k).length = k+8 := by
  simp [header]

theorem twice (x : ℕ) (l : List ℤ) (W : ℕ) (h : At P pc [.add 0 0 0]) :
    Steps P pc (loadWords W ((x:ℤ)::l)) (pc+1) (loadWords W (((2*x:ℕ):ℤ)::l)) 1 := by
  apply Steps.one
  intro fuel
  rw [exec,h.get]
  change exec P fuel (pc+1) (wr (loadWords W ((x:ℤ)::l)) 0
    (BitVec.ofInt W x + BitVec.ofInt W x)) = _
  rw [← BitVec.ofInt_add, show 2*x=x+x by omega, Int.natCast_add]
  congr 1
  funext j
  rcases j with n|n
  · cases n with
    | zero => rfl
    | succ n =>
      simp [wr,loadWords]
      intro bad
      omega
  · unfold wr loadWords
    rw [if_neg (by omega), if_pos (by omega),if_pos (by omega)]

theorem seed2 (u : Input κ) (W : ℕ) (a : At P 2 (boot k)) :
    Steps P 2 (raw W u) 7 (wr (baseMem W u) (-3) (BitVec.ofInt W (1:ℕ))) 5 := by
  unfold boot at a
  have h1 : Steps P 2 (raw W u) 3 (wr (raw W u) (-5) 1) 1 := by
    apply Steps.one; intro fuel; rw [exec,a.left.get]; rfl
  have h2 : Steps P 3 (wr (raw W u) (-5) 1) 4 (seed W u) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 3 .reject = _ := a.right.left.get
    rw [exec,ha]
    change exec P fuel 4 (wr _ (-1) (0#W - 1#W)) = _
    have he : 0#W - 1#W = BitVec.ofInt W (-1) := (of_sub W 0 1).symm
    rw [he]; rfl
  have h3 : Steps P 4 (seed W u) 5 (wr (seed W u) (-4) (BitVec.ofInt W (u.n+1 : ℕ))) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 4 .reject = _ := a.right.right.left.get
    rw [exec,ha,Int.natCast_add,BitVec.ofInt_add]; rfl
  have h4 : Steps P 5 (wr (seed W u) (-4) (BitVec.ofInt W (u.n+1 : ℕ))) 6 (baseMem W u) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 5 .reject = _ := a.right.right.right.left.get
    rw [exec,ha]
    change exec P fuel 6 (wr (wr (seed W u) (-4) _) (-4)
      (BitVec.ofInt W (u.n+1 : ℕ) + BitVec.ofInt W (1:ℕ))) = _
    rw [← BitVec.ofInt_add, ← Int.natCast_add]
    congr 1; funext j; by_cases hj : j = -4 <;> simp [baseMem,wr,hj]
    congr 1
  have h5 : Steps P 6 (baseMem W u) 7 (wr (baseMem W u) (-3) (BitVec.ofInt W (1:ℕ))) 1 := by
    apply Steps.one; intro fuel
    have ha : P.getD 6 .reject = _ := a.right.right.right.right.left.get
    rw [exec,ha]; rfl
  exact (((h1.trans h2).trans h3).trans h4).trans h5

theorem boot2 (u : Input κ) (W : ℕ) (a : At P 2 (boot k)) :
    Steps P 2 (raw W u) (k+8) (pack ((u.n+2)^k) W (initial ((u.n+2)^k) u)) (k+6) := by
  have start := seed2 u W a
  unfold boot at a
  have h := a.right.right.right.right.right
  have hp := power_run (pc := 7) (m := baseMem W u) (n := u.n+2) h.left rfl 1
  rw [Nat.one_mul] at hp
  have hend := h.right.get
  simp only [power_length, List.length_singleton] at hend
  let B := (u.n+2)^k
  have last : Steps P (7+k) (wr (baseMem W u) (-3) (BitVec.ofInt W B)) (k+8)
      (pack B W (initial B u)) 1 := by
    apply Steps.one; intro fuel
    rw [exec,hend]
    change exec P fuel (7+k+1) (wr (wr (baseMem W u) (-3) (BitVec.ofInt W B)) (-4)
      (BitVec.ofInt W B + BitVec.ofInt W (1:ℕ))) = _
    rw [← BitVec.ofInt_add, ← Int.natCast_add, show 7+k+1 = k+8 by omega]
    congr 1; funext addr
    match addr with
    | .ofNat j => simp [wr,baseMem,seed,raw,loadWords,pack,initial]
    | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc 4 | .negSucc (_ + 5) => rfl
  exact ((start.trans hp).trans last).mono (by omega)


theorem header_run (u : Input κ) (n W : ℕ) (hs : u.n=4*n) (h : At P 0 (header k)) :
    Steps P 0 (loadWords W ((n:ℤ)::List.ofFn u.x)) (header k).length
      (pack ((u.n+2)^k) W (initial ((u.n+2)^k) u)) (k+8) := by
  rw [header_length]
  unfold header at h
  have first := twice n (List.ofFn u.x) W h.left
  have second := twice (2*n) (List.ofFn u.x) W h.right.left
  have both := first.trans second
  rw [show 2*(2*n)=u.n by omega] at both
  exact (both.trans (boot2 u W h.right.right)).mono (by omega)

end MinPlusHeader

#print axioms MinPlusHeader.header_run
