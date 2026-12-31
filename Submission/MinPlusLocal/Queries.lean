/-
  From the exact scheduled column result to simultaneous equality queries
  on all diagonals. The construction includes the cost of signed key packing.
-/
import Submission.MinPlusLocal.Loop
import Submission.MinPlusLocal.Schedule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
open Boost Boost.Column MinPlusLayout MinPlusAccess MinPlusLoop MinPlusTime
namespace MinPlusQueries

variable {n κ : ℕ}

def input (x : Values n) (bound : ∀ j, (signed x j).natAbs ≤ (4*n)^κ) :
    Input κ := ⟨4*n, signed x, bound⟩

theorem separated (x : Values n) (bound : ∀ j, (signed x j).natAbs ≤ (4*n)^κ) :
    Separated (input x bound) := by
  constructor
  · intro i j hi hj he
    exact same_role x i j (.inl ⟨(roles _).1.mp hi, (roles _).1.mp hj⟩) he
  · intro i j hi hj he
    exact same_role x i j (.inr (.inl ⟨(roles _).2.1.mp hi, (roles _).2.1.mp hj⟩)) he
  · intro i j hi hj he
    exact same_role x i j (.inr (.inr ⟨(roles _).2.2.mp hi, (roles _).2.2.mp hj⟩)) he

theorem logical_match (x : Values n) (bound : ∀ j, (signed x j).natAbs ≤ (4*n)^κ)
    (k : Slot n) (r : Pair n) : good (input x bound) k r ↔ matchAt x k r := by
  rw [← signed_iff]
  unfold good
  simp only [(roles _).1,(roles _).2.1,(roles _).2.2,role,isTarget,input,and_assoc]

theorem output_eq (x : Values n) (bound : ∀ j, (signed x j).natAbs ≤ (4*n)^κ) :
    output (input x bound) = array (MinPlusLayout.count x) := by
  unfold output Boost.Offset.CountRows.numbers array
  apply congrArg (Val.tab (k := 4*n))
  funext k
  apply congrArg Val.num
  apply Finset.sum_congr rfl
  intro r _
  exact ite_congr (propext (logical_match x bound k r)) (fun _ => rfl) (fun _ => rfl)

theorem at_rate {r : ℚ} (hr : 1 < r) (schedule : ∀ k, TimeBound k r) :
    BatchQueries r := by
  intro I n e x hx
  have encoded := code_known hx
  obtain ⟨k,hk⟩ := input_exponent (n := n) (x := fun i => signed (x i)) encoded.poly
  let u : I → Interleaved k := fun i => ⟨input (x i) (hk i),separated (x i) (hk i)⟩
  have ready : Can (size n) e (size n) (fun i => (u i).val.env) :=
    materialize (x := fun i => signed (x i)) encoded.fast (fun _ => le_rfl)
  obtain ⟨t,program,estimate⟩ := schedule k
  have solve : Can (size n) (fun i => (u i).val.env) (t ∘ size n)
      (fun i => output (u i).val) := program.weaken u
  exact ((linear hr ready).serial (of_upper hr (t := t) estimate solve)).congr
    (fun i => output_eq (x i) (hk i))

theorem one_lt_rate : 1 < published := by
  unfold published
  norm_num

theorem from_available (oracle : Available) : BatchQueries published :=
  at_rate one_lt_rate (Boost.Column.from_available oracle)

end MinPlusQueries
#print axioms MinPlusQueries.output_eq
#print axioms MinPlusQueries.from_available
