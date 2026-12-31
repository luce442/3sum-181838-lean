/-
  Simultaneous minima, least left witnesses, and multiplicities in the Can
  time model. The only algorithmic premise is the all-target query contract
  at a rate strictly above linear. Schedule.lean and Queries.lean specialize
  that premise to the fixed upstream construction.
-/
import Submission.MinPlusLocal.Loop
import Submission.MinPlusLocal.Witness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
open Boost Boost.Detect MinPlusLayout MinPlusScaling MinPlusAccess MinPlusTime MinPlusLoop
namespace MinPlusResult

section
variable {r : ℚ} {I : Type} {n M : I → ℕ} {e : I → Val} {x d : Vector n}

theorem radius_known (n : I → ℕ) (e : I → Val) :
    Value (size n ∘ Sigma.fst) (ext e (size n))
      (fun z => radix (n z.1)) := by
  have f := (length_fast n e).add (.const 1)
  have p := (length_poly n).add (.const 1)
  exact z_of_nat (Fast.extend f (size n)) (p.comp Sigma.fst)

theorem encoded (hx : Known (size n) e x)
    (fm : FastN (size n) e M) (pm : Poly (size n) M) :
    Known (size n) e (fun i => encode (x i) (M i)) := by
  let N := size n
  have idx : FastN (N ∘ Sigma.fst) (ext e N) (fun z => z.2.val) := FastN.idx
  have p := (Poly.self N).index
  have rem := idx.mod (.const 4) p (.const 4)
  have rempoly : Poly (N ∘ Sigma.fst) (fun z : Idx N => z.2.val % 4) :=
    (Poly.const 4).mono fun _ => (Nat.mod_lt _ (by decide)).le
  have test := rem.eq (.const 0) rempoly (.const 0)
  have attached := choose_value test
    (z_of_nat (index_fast idx p) (key_index_poly p)) (Value.const 0)
  have shift := z_of_nat (Fast.extend fm N) (pm.comp Sigma.fst)
  exact ((radius_known n e).mul (hx.add shift)).add attached

theorem quotient (hd : Known (size n) e d) :
    Known (size n) e (fun i z => d i z / radix (n i)) := by
  have f := (length_fast n e).add (.const 1)
  have p := (length_poly n).add (.const 1)
  exact div_value hd (Fast.extend f (size n)) (p.comp Sigma.fst) (fun _ => Nat.succ_pos _)

theorem all_outputs (hr : 1 < r) (query : BatchQueries r)
    (hx : Known (size n) e x) (hd : Known (size n) e d)
    (fm : FastN (size n) e M) (pm : Poly (size n) M) :
    Runs r (size n) e (fun i => (decode (x i) (M i) (d i)).table) := by
  let N := size n
  have shift := z_of_nat (Fast.extend fm N) (pm.comp Sigma.fst)
  have q := quotient hd
  have value : Known N e (fun i => values (d i) (M i)) :=
    q.sub ((Value.const 2).mul shift)
  have idx : FastN (N ∘ Sigma.fst) (ext e N) (fun z => z.2.val) := FastN.idx
  have test := target_fast idx (Poly.self N).index
  have first : Known N e (fun i => witness (d i)) := hd.sub ((radius_known n e).mul q)
  have count := query n e (fun i => gate (x i) (values (d i) (M i)))
    (choose_value test value hx)
  have val := linear hr (materialize (x := fun i => values (d i) (M i)) value.fast (fun _ => le_rfl))
  have wit := linear hr (materialize (x := fun i => witness (d i)) first.fast (fun _ => le_rfl))
  exact val.parallel (wit.parallel count)

end

/-- A polynomial magnitude bound suffices to choose one common bit length
    for all inputs of that size. This proof includes the final tie query. -/
theorem solve (r : ℚ) (hr : 1 < r) (query : BatchQueries r) : Solved r := by
  intro κ
  let n := Problem.n (κ := κ)
  let N := size n
  let x : Vector n := fun u => u.data
  let e := fun u => array (x u)
  let M := fun u => (N u + 2)^κ
  have hx : Known N e x := ⟨read_array Can.id,κ,fun j => j.1.mag j.2⟩
  have fm : FastN N e M :=
    ((show FastN N e N from Can.size).add (.const 2)).pow (.const κ) (Slow.const κ)
  have pm : Poly N M := ((Poly.self _).add (.const 2)).pow κ
  let code := fun u => encode (x u) (M u)
  have access : Known N e code := encoded hx fm pm
  obtain ⟨K,hK⟩ := access.poly
  let L := fun u => Digits.cap (N u) K
  have sl : Short N L := Digits.cap_short N K
  have fl : FastN N e L := Digits.cap_fast K
  have upper (u : Problem κ) (j : Slot u.n) : code u j < 2^L u := by
    have h : (code u j).natAbs < 2^L u := Digits.lt_cap_pow (hK ⟨u,j⟩)
    have hh : ((code u j).natAbs : ℤ) < 2^L u := by exact_mod_cast h
    omega
  let d := fun u => stage (code u) (L u) (L u)
  let y := fun u => decode (x u) (M u) (d u)
  refine ⟨y,fun u => from_loop (x u) (M u) (L u) u.mag (upper u),?_⟩
  let env u := (e u).pair (array (d u))
  have run : Runs r N e env := (all_steps hr query access fl sl).keep
  have he : Fast N env e := Can.fst _ _
  have x' : Known N env x := reindex hx id he
  have d' : Known N env d := ⟨read_array (Can.snd _ _),
    stage_bound code sl (fun _ => le_rfl)⟩
  exact run.serial (all_outputs hr query x' d' (Fast.comp he fm) pm)

end MinPlusResult
#print axioms MinPlusResult.all_outputs
#print axioms MinPlusResult.solve
