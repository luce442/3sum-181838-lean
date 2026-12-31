/-
  Two all-target queries per bit, and the cost of the whole iteration.
  No unbounded checks on numerical registers; even the dummy output has a
  polynomial bound independently of whether any diagonal pair exists.
-/
import Submission.MinPlusLocal.Scaling
import Submission.MinPlusLocal.Access
import Submission.MinPlusLocal.Budget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open scoped Classical
open Boost Boost.Detect MinPlusLayout MinPlusScaling MinPlusAccess MinPlusTime
namespace MinPlusLoop

/-- Equality counting at every slot, including zeros at non-targets. -/
def BatchQueries (r : ℚ) : Prop :=
  ∀ {J : Type} (n : J → ℕ) (e : J → Val) (x : Vector n), Known (size n) e x →
    Runs r (size n) e (fun i => array (MinPlusLayout.count (x i)))

variable {I : Type} {n L m : I → ℕ} {e : I → Val} {x : Vector n} {r : ℚ}

theorem count_bound (x : Vector n) :
    Bounded (size n) (fun i => MinPlusLayout.count (x i)) := by
  let v := (Sigma.fst : Idx (size n) → I)
  have self := (Poly.self (size n)).comp v
  apply (self.mul self).mono
  intro z
  change (MinPlusLayout.count (x z.1) z.2).natAbs ≤ size n z.1 * size n z.1
  rw [count_eq,Int.natAbs_natCast]
  apply (Finset.card_le_univ _).trans
  simp [Pair,Slot,size]

theorem stage_bound (x : Vector n) (sl : Short (size n) L) (le : ∀ i, m i ≤ L i) :
    Bounded (size n) (fun i => stage (x i) (L i) (m i)) := by
  let v := (Sigma.fst : Idx (size n) → I)
  apply ((((sl.mono le).add (Short.const 1)).pow 2).comp v).mono
  intro z
  have h := stage_limit (x z.1) (L z.1) (m z.1) z.2
  have hp : stage (x z.1) (L z.1) (m z.1) z.2 ≤ ((2^(m z.1+1) : ℕ) : ℤ) := by
    push_cast
    omega
  change (stage (x z.1) (L z.1) (m z.1) z.2).natAbs ≤ 2^(m z.1+1)
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,abs_of_nonneg h.1]
  exact hp

theorem probe_known (hx : Known (size n) e x)
    (fl : FastN (size n) e L) (sl : Short (size n) L) (fm : FastN (size n) e m)
    (le : ∀ i, m i ≤ L i)
    (hd : Fast (size n) e (fun i => array (stage (x i) (L i) (m i)))) (a : ℤ) :
    Known (size n) e (fun i => probe (x i) (L i) (m i) a) := by
  let N := size n
  let v := (Sigma.fst : Idx N → I)
  let power (i : I) := L i - (m i+1)
  have short : Short N power := sl.mono fun _ => Nat.sub_le _ _
  have exponent : FastN N e power := fl.sub (fm.add (.const 1)) sl.poly
    ((sl.mono le).poly.add (.const 1))
  have fd := (FastN.const 2).pow exponent short.slow
  have terms := div_value hx (Fast.extend fd N) ((short.pow 2).comp v)
    (fun _ => Nat.pow_pos (by decide))
  have d : Known N e (fun i => stage (x i) (L i) (m i)) :=
    ⟨read_array hd,stage_bound x sl le⟩
  have branch := target_fast (FastN.idx (n := N) (e := e) (len := N)) (Poly.self N).index
  have merged := choose_value branch (((Value.const 2).mul d).add (.const a)) terms
  unfold Known
  simpa only [probe,gate,topBits,N,power,v,Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat]
    using merged

theorem step_cost (hr : 1 < r) (query : BatchQueries r) (hx : Known (size n) e x)
    (fl : FastN (size n) e L) (sl : Short (size n) L) (fm : FastN (size n) e m)
    (le : ∀ i, m i ≤ L i)
    (hd : Fast (size n) e (fun i => array (stage (x i) (L i) (m i)))) :
    Runs r (size n) e (fun i => array (stage (x i) (L i) (m i+1))) := by
  let N := size n
  let p a i := probe (x i) (L i) (m i) a
  let c a i := array (MinPlusLayout.count (p a i))
  have q (a : ℤ) : Runs r N e (c a) := query n e (p a) (probe_known hx fl sl fm le hd a)
  let env i := (e i).pair ((c 0 i).pair (c 1 i))
  have init : Runs r N e env := ((q 0).parallel (q 1)).keep
  have back : Fast N env e := Can.fst _ _
  have f0 : Fast N env (c 0) := Fast.fst (Can.snd _ _)
  have f1 : Fast N env (c 1) := Fast.snd (Can.snd _ _)
  have z0 : Known N env (fun i => MinPlusLayout.count (p 0 i)) :=
    ⟨read_array f0,count_bound _⟩
  have z1 : Known N env (fun i => MinPlusLayout.count (p 1 i)) :=
    ⟨read_array f1,count_bound _⟩
  have f : Reads N env (fun i => stage (x i) (L i) (m i)) := read_array (Fast.comp back hd)
  have doubled := (FastZ.const 2).mul f
  have select := z0.zero.not.iteZ doubled
    (z1.zero.not.iteZ (doubled.add (.const 1)) (doubled.add (.const 2)))
  refine init.serial (linear hr (materialize (x := fun i => stage (x i) (L i) (m i+1)) ?_
    (fun _ => le_rfl)))
  apply select.congr
  intro z
  apply congrArg Val.num
  exact (step_stage (x z.1) (L z.1) (m z.1) z.2).symm

/-- Simultaneous iteration in a single Can program, with a length-dependent
    time function and the underlying exponent unchanged. -/
theorem all_steps (hr : 1 < r) (query : BatchQueries r) (hx : Known (size n) e x)
    (fl : FastN (size n) e L) (sl : Short (size n) L) :
    Runs r (size n) e (fun i => array (stage (x i) (L i) (L i))) := by
  let N := size n
  let v := (Sigma.fst : Idx L → I)
  let state := fun i j => array (stage (x i) (L i) j)
  let env := fun z : Idx L => (ext e L z).pair (state z.1 z.2.val)
  have init : Fast N e (fun i => state i 0) := zero_array N e
  have back : Fast (N ∘ v) env (e ∘ v) := Fast.fst (Can.fst _ _)
  have rd : FastN (N ∘ v) env (fun z => z.2.val) := Fast.snd (Can.fst _ _)
  exact loop fl sl.slow state init (step_cost (n := n ∘ v) hr query
    (reindex hx v back) (Tensor.pullFast v back fl) (sl.comp v) rd (fun z => z.2.isLt.le)
    (Can.snd _ _))

end MinPlusLoop
#print axioms MinPlusLoop.probe_known
#print axioms MinPlusLoop.all_steps
