/-
  Read and write conventions for the actual word RAM. The first positive
  cells hold each pair A[i], B[i] followed by two zero words. The answer
  triples are consecutive after the entire input.
-/
import Submission.MinPlusLocal.Blit
import Submission.MinPlusLocal.FlatCost
import Submission.MinPlusLocal.Header
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open scoped Classical
open Boost Boost.RAM EndStatement MinPlusArrays MinPlusResult MinPlusAccess MinPlusFlat
namespace MinPlusMemory

abbrev Arrays (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)
def series {n : ℕ} (x : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then x ⟨i,h⟩ else 0
def words {n : ℕ} (x : Arrays n) :=
  List.ofFn (MinPlusLayout.raw n (series x.1) (series x.2) (fun _ => 0))

/-- Same SolvedInTime definition and RAM instructions as the upstream
    statement. The parameter is n, not the padded number of words. -/
def convolution : EndStatement.Problem where
  Instance := Arrays
  input := words
  output := fun {n} x => Answer n (series x.1) (series x.2)

variable {κ n B : ℕ}

def arrays (κ : ℕ) (x : Arrays n) (h : ∀ a ∈ words x, a.natAbs ≤ n^κ) :
    InputArrays κ where
  n := n
  A := series x.1
  B := series x.2
  ma := by
    intro i hi
    refine (h _ (List.mem_ofFn.mpr ⟨MinPlusLayout.left ⟨i,hi⟩,?_⟩)).trans ?_
    · exact MinPlusLayout.raw_left _ _ _ _
    · exact Nat.pow_le_pow_left (by omega) _
  mb := by
    intro i hi
    refine (h _ (List.mem_ofFn.mpr ⟨MinPlusLayout.right ⟨i,hi⟩,?_⟩)).trans ?_
    · exact MinPlusLayout.raw_right _ _ _ _
    · exact Nat.pow_le_pow_left (by omega) _

/- The copy argument works for *every* four-slot array. For equality
   queries the last two input slots hold targets and need not be zero. -/
def physical (u : MinPlusResult.Problem κ) : Input (2*κ) where
  n := 4*u.n
  x := u.data
  mag := by
    intro i
    have hn : 4 ≤ 4*u.n := by have h : i.val < 4*u.n := i.isLt; omega
    refine (u.mag i).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _

theorem marker_bigger (N κ : ℕ) :
    (N:ℤ) < mark κ N ∧ ((N+2 : ℕ) : ℤ)^κ < mark κ N := by
  have one : N < (N+2)^(κ+1) := by
    apply (show N < N+2 by omega).trans_le
    simpa only [pow_one] using Nat.pow_le_pow_right (n := N+2) (by omega) (by omega : 1 ≤ κ+1)
  have two : (N+2)^κ < (N+2)^(κ+1) := Nat.pow_lt_pow_right (by omega) (by omega)
  unfold mark
  exact ⟨by exact_mod_cast one, by exact_mod_cast two⟩

theorem before_marker (u : MinPlusResult.Problem κ) (B j : ℕ) :
    (initial B (physical u)).mem j < mark κ (4*u.n) := by
  obtain ⟨big,large⟩ := marker_bigger (4*u.n) κ
  cases j with
  | zero => exact big
  | succ j =>
    change (((4*u.n : ℕ) : ℤ) :: List.ofFn u.data).getD (j+1) 0 < _
    rw [List.getD_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    split
    · rename_i hj
      have b := u.mag ⟨j,hj⟩
      have bi : ((u.data ⟨j,hj⟩).natAbs : ℤ) ≤ ((4*u.n+2 : ℕ) : ℤ)^κ :=
        by exact_mod_cast b
      change u.data ⟨j,hj⟩ < _
      omega
    · change (0:ℤ) < _
      omega

/-- A marker at the very end of the source cannot lie in the initial
    memory block. Its separation leaves room for the whole destination. -/
theorem deliver {z : State} (u : MinPlusResult.Problem κ) (y : Result u.n)
    (room : 7*(4*u.n)+1 ≤ B)
    (frame : Frame 0 (initial B (physical u)) z)
    (rep : Rep B (fun _ => False) z (z.reg 0) (array (flat κ y))) :
    ∃ v, Runs B MinPlusCopy.send z v (21*(4*u.n)+9) ∧
      ∀ j : Fin (3*(4*u.n)), v.mem (4*u.n+1+j.val) = flat κ y j := by
  let N := 4*u.n
  obtain ⟨a,ha,space,items⟩ := rep.array
  have lim : B+1 ≤ z.hp := frame.le
  have hdata (j : Fin (3*N)) : z.mem (a+j.val) = flat κ y j := by
    have hj : j.val < B := by have := j.isLt; unfold N at *; omega
    have found := items j.val hj
    change Rep B _ z _ (if h : j.val < 3*N then Val.num (flat κ y ⟨j.val,h⟩) else .num 0) at found
    rw [dif_pos j.isLt] at found
    exact found.num_eq
  have ordered : 0 < 3*N → N+1+3*N ≤ a := by
    intro hn
    let k : Fin (3*N) := ⟨3*N-1,by omega⟩
    have hk : k.val+1=3*N := by change 3*N-1+1=3*N; omega
    have high : B+1 ≤ a+k.val := by
      by_contra h
      have low := frame.mem (a+k.val) (show a+k.val < B+1 by omega)
      have strict := before_marker u B (a+k.val)
      rw [← low,hdata,MinPlusFlat.last _ _ _ hk] at strict
      exact (lt_irrefl _ strict)
    change 7*N+1 ≤ B at room
    omega
  have header : z.mem 0 = N := frame.mem 0 (show 0 < B+1 by omega)
  change 7*N+1 ≤ B at room
  exact MinPlusCopy.send_correct _ ha header (by omega) (by omega) (by omega) ordered hdata

end MinPlusMemory
#print axioms MinPlusMemory.before_marker
#print axioms MinPlusMemory.deliver
