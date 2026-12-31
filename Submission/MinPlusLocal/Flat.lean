/-
  Flatten the three mathematical output tables. At offsets 3*k, 3*k+1,
  3*k+2 the array holds the exact value, least left index and multiplicity.
  One spare word at the end separates this table from the input block.
-/
import Submission.MinPlusLocal.Plain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open scoped Classical
open Boost MinPlusLayout MinPlusAccess MinPlusTime MinPlusResult MinPlusArrays
namespace MinPlusFlat

variable {n κ : ℕ}

def mark (κ N : ℕ) : ℤ := ((N+2 : ℕ) : ℤ)^(κ+1)
def cap (κ N : ℕ) : ℕ := (N+2)^(κ+3)

def position (j : Fin (3*(4*n))) : Slot n :=
  ⟨(4*((j.val/3)/2)+2+(j.val/3)%2)%(4*n),Nat.mod_lt _ (by have := j.isLt; omega)⟩

def flat (κ : ℕ) (y : Result n) (j : Fin (3*(4*n))) : ℤ :=
  if j.val+1=3*(4*n) then mark κ (4*n) else
    if j.val%3=0 then y.value (position j) else
    if j.val%3=1 then y.first (position j) else y.ways (position j)

def offset (k : Fin (2*n)) (j : Fin 3) : Fin (3*(4*n)) := ⟨3*k.val+j.val,by omega⟩

theorem position_of_offset (k : Fin (2*n)) (j : Fin 3) : position (offset k j) = target k := by
  apply Fin.ext
  change (4*((3*k.val+j.val)/3/2)+2+((3*k.val+j.val)/3)%2)%(4*n) = 4*(k.val/2)+2+k.val%2
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem entries (κ : ℕ) (y : Result n) (k : Fin (2*n)) :
    flat κ y (offset k 0) = y.value (target k) ∧
    flat κ y (offset k 1) = y.first (target k) ∧
    flat κ y (offset k 2) = y.ways (target k) := by
  have spare (j : Fin 3) : (offset k j).val+1 ≠ 3*(4*n) := by
    change 3*k.val+j.val+1 ≠ 3*(4*n)
    omega
  have rem (j : Fin 3) : (offset k j).val % 3 = j.val := by
    change (3*k.val+j.val)%3=j.val
    omega
  simp [flat,spare,rem,position_of_offset]

theorem last (κ : ℕ) (y : Result n) (j : Fin (3*(4*n))) (hj : j.val+1=3*(4*n)) :
    flat κ y j = mark κ (4*n) := if_pos hj

/-- Ordinary contiguous output. Only offsets below 3*(2*n-1) matter. -/
def Answer (n : ℕ) (A B : ℕ → ℤ) (out : ℕ → ℤ) : Prop :=
  ∀ k : Fin (2*n), k.val+1 < 2*n →
    let v := out (3*k.val)
    let i₀ := out (3*k.val+1)
    let c := out (3*k.val+2)
    (∀ i j : ℕ, i < n → j < n → i+j=k.val → v ≤ A i+B j) ∧
    (∃ i j : ℕ, i < n ∧ j < n ∧ i+j=k.val ∧ A i+B j = v ∧ i₀=i) ∧
    (∀ i j : ℕ, i < n → j < n → i+j=k.val → A i+B j = v → i₀ ≤ (i : ℤ)) ∧
    c = ((matching n A B (fun _ => v) k.val).card : ℤ)

/-- The finite signed representation is wide enough for every observed word.
    Unused cells need not satisfy a numerical bound. -/
theorem component_bound (u : InputArrays κ) (y : Result u.n) (spec : Spec u y)
    (k : Fin (2*u.n)) (hk : k.val+1 < 2*u.n) :
    (y.value (target k)).natAbs ≤ cap κ (4*u.n) ∧
    (y.first (target k)).natAbs ≤ cap κ (4*u.n) ∧
    (y.ways (target k)).natAbs ≤ cap κ (4*u.n) := by
  obtain ⟨_,⟨i,j,hi,hj,_,he,hf⟩,_,hc⟩ := spec k hk
  let N := 4*u.n+2
  have positive : 2 ≤ N := by unfold N; omega
  have large : N^2 ≤ cap κ (4*u.n) := by
    change N^2 ≤ N^(κ+3)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have size : u.n ≤ N := by unfold N; omega
  have slot : u.n^2 ≤ cap κ (4*u.n) := (Nat.pow_le_pow_left size 2).trans large
  have one : u.n ≤ cap κ (4*u.n) :=
    size.trans (by simpa using (Nat.pow_le_pow_right (n := N) (by omega) (by decide : 1 ≤ 2)).trans large)
  refine ⟨?_,?_,?_⟩
  · rw [← he]
    have h : (4*u.n+2)^κ + (4*u.n+2)^κ ≤ cap κ (4*u.n) := by
      change N^κ+N^κ ≤ N^(κ+3)
      rw [pow_add,← mul_two]
      exact Nat.mul_le_mul_left _ (positive.trans (by
          simpa using Nat.pow_le_pow_right (n := N) (by omega) (by decide : 1 ≤ 3)))
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (u.ma i hi) (u.mb j hj)).trans h)
  · rw [hf,Int.natAbs_natCast]
    exact hi.le.trans one
  · rw [hc,Int.natAbs_natCast]
    apply (Finset.card_le_univ _).trans
    simpa [pow_two] using slot

theorem read_output (u : InputArrays κ) (y : Result u.n) (spec : Spec u y)
    (out : ℕ → ℤ)
    (h : ∀ j, (flat κ y j).natAbs ≤ cap κ (4*u.n) → out j.val = flat κ y j) :
    Answer u.n u.A u.B out := by
  intro k hk
  have b := component_bound u y spec k hk
  obtain ⟨a1,a2,a3⟩ := entries κ y k
  have c1 : out (3*k.val) = y.value (target k) :=
    (h (offset k 0) (a1.symm ▸ b.1)).trans a1
  have c2 : out (3*k.val+1) = y.first (target k) :=
    (h (offset k 1) (a2.symm ▸ b.2.1)).trans a2
  have c3 : out (3*k.val+2) = y.ways (target k) :=
    (h (offset k 2) (a3.symm ▸ b.2.2)).trans a3
  dsimp only
  rw [c1,c2,c3]
  exact spec k hk

end MinPlusFlat

#print axioms MinPlusFlat.entries
#print axioms MinPlusFlat.component_bound
#print axioms MinPlusFlat.read_output
