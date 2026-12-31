/-
  Building and reading arrays in the upstream Can model. All operations on
  addresses use polynomial bounds; in particular this includes / 4 and % 4.
-/
import Submission.MinPlusLocal.Layout
import Submission.Boost.Digits
import Submission.Boost.TensorLoop

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical
open Boost Boost.Detect MinPlusLayout
namespace MinPlusAccess

variable {I J : Type}

abbrev size (n : I → ℕ) (i : I) := 4*n i
abbrev Data (n : I → ℕ) := ∀ i, Fin (n i) → ℤ
abbrev Vector (n : I → ℕ) := Data (size n)

def array {n : ℕ} (f : Fin n → ℤ) := Val.tab fun j => .num (f j)

abbrev Bounded (m : I → ℕ) (x : Data m) :=
  Poly (m ∘ Sigma.fst) (fun z : Idx m => (x z.1 z.2).natAbs)
abbrev Reads (m : I → ℕ) (e : I → Val) (x : Data m) :=
  FastZ (m ∘ Sigma.fst) (ext e m) (fun z => x z.1 z.2)
abbrev Known (m : I → ℕ) (e : I → Val) (x : Data m) :=
  Value (m ∘ Sigma.fst) (ext e m) (fun z => x z.1 z.2)

section
variable {m t : I → ℕ} {e : I → Val} {x : Data m}

theorem materialize (h : Reads m e x) (ht : ∀ i, m i ≤ t i) :
    Can m e t (fun i => array (x i)) := by
  apply (Can.tabBound (b := fun _ => 1) (Poly.self m) Can.size
    (fun i j => .num (x i j)) (fun _ => Nat.one_pos) (Fast.any h _)).le
  simpa using ht

theorem read_array (h : Fast m e (fun i => array (x i))) : Reads m e x := by
  let v := (Sigma.fst : Idx m → I)
  exact Fast.get (len := m ∘ v) (f := fun z k => Val.num (x z.1 k))
    (Fast.extend h m) (fun z => z.2) FastN.idx ((Poly.self m).comp v)

theorem reindex (h : Known m e x) (v : J → I) {env : J → Val}
    (ha : Fast (m ∘ v) env (e ∘ v)) :
    Known (m ∘ v) env (fun i => x (v i)) := by
  let f : Idx (m ∘ v) → Idx m := fun z => ⟨v z.1,z.2⟩
  have henv : Fast (m ∘ v ∘ Sigma.fst) (ext env (m ∘ v)) ((ext e m) ∘ f) :=
    Fast.pair (Fast.extend ha (m ∘ v)) (FastN.idx (n := m ∘ v) (e := env) (len := m ∘ v))
  exact ⟨Fast.comp henv (Fast.pull h.fast f),h.poly.comp f⟩

/-- All array cells outside the stored part default to zero in Val.tab.
    The all-zero initial state can thus be represented by a single cell. -/
theorem zero_array (m : I → ℕ) (e : I → Val) :
    Fast m e (fun i => array (fun _ : Fin (m i) => (0 : ℤ))) := by
  have short : Fast m e (fun _ => Val.tab (fun _ : Fin 1 => .num 0)) :=
    Fast.tab (FastN.const 1) (Slow.const 1) (fun _ _ => .num 0) (Can.const 0)
  apply short.congr
  intro i
  unfold array Val.tab
  apply congrArg Val.arr
  funext j
  split_ifs <;> rfl

end

section
variable {m a : I → ℕ} {e : I → Val}

theorem index_fast (f : FastN m e a) (p : Poly m a) : FastN m e (fun i => index (a i)) := by
  have q := f.div (.const 4) p (.const 4)
  have r := f.mod (.const 4) p (.const 4)
  have pq : Poly m (fun i => a i / 4) := p.mono fun _ => Nat.div_le_self .. 
  have pr : Poly m (fun i => a i % 4) := (Poly.const 4).mono fun _ => (Nat.mod_lt _ (by decide)).le
  have big := ((FastN.const 2).mul q).add r
  exact (r.lt (.const 2) pr (.const 2)).iteN q
    (big.sub (.const 2) (((Poly.const 2).mul pq).add pr) (.const 2))

theorem target_fast (f : FastN m e a) (p : Poly m a) :
    FastP m e (fun i => isTarget (a i)) := by
  have r := f.mod (.const 4) p (.const 4)
  have pr : Poly m (fun i => a i % 4) := (Poly.const 4).mono fun _ => (Nat.mod_lt _ (by decide)).le
  exact (FastN.const 2).le r (.const 2) pr

theorem key_index_poly (p : Poly m a) : Poly m (fun i => index (a i)) := by
  apply (((Poly.const 2).mul p).add (.const 4)).mono
  intro i
  unfold index
  split <;> omega

theorem z_of_nat (f : FastN m e a) (p : Poly m a) : Value m e (fun i => (a i : ℤ)) :=
  ⟨f.cast,by simpa only [Int.natAbs_natCast] using p⟩

theorem choose_value {a b : I → ℤ} {P : I → Prop} [DecidablePred P]
    (test : FastP m e P) (f : Value m e a) (g : Value m e b) :
    Value m e (fun i => if P i then a i else b i) := by
  refine ⟨test.iteZ f.fast g.fast,(f.poly.add g.poly).mono ?_⟩
  intro i
  split <;> omega

theorem div_value {a : I → ℤ} {d : I → ℕ}
    (f : Value m e a) (g : FastN m e d) (pg : Poly m d) (pd : ∀ i, 0 < d i) :
    Value m e (fun i => a i / (d i : ℤ)) := by
  refine ⟨f.fast.div g.cast f.poly (z_of_nat g pg).poly,f.poly.mono ?_⟩
  intro i
  have pos : (0 : ℤ) < d i := by exact_mod_cast pd i
  rcases le_total 0 (a i) with ha|ha
  · have lo := Int.ediv_nonneg ha pos.le
    have hi := Int.ediv_le_self (d i) ha
    omega
  · have l : a i ≤ a i / (d i : ℤ) := by
      apply (Int.le_ediv_iff_mul_le pos).mpr
      nlinarith
    have h : a i / (d i : ℤ) < 1 := by
      rw [Int.ediv_lt_iff_lt_mul pos]
      omega
    omega

end

section
variable {n : I → ℕ} {e : I → Val} {x : Vector n}

theorem length_fast (n : I → ℕ) (e : I → Val) : FastN (size n) e n := by
  apply ((show FastN (size n) e (size n) from Can.size).div (.const 4)
    (Poly.self _) (.const 4)).congr
  intro i
  apply congrArg Val.nat
  change 4*n i/4 = n i
  omega

theorem length_poly (n : I → ℕ) : Poly (size n) n :=
  (Poly.self _).mono fun i => by unfold size; omega

theorem code_known (h : Known (size n) e x) :
    Known (size n) e (fun i => signed (x i)) := by
  have radix := (FastN.const 2).mul (length_fast n e)
  have pr := (Poly.const 2).mul (length_poly n)
  have idx : FastN (size n ∘ Sigma.fst) (ext e (size n)) (fun z => z.2.val) := FastN.idx
  have p := (Poly.self (size n)).index
  have k := ((z_of_nat (Fast.extend radix (size n)) (pr.comp Sigma.fst)).mul h).add
    (z_of_nat (index_fast idx p) (key_index_poly p))
  have test := target_fast idx p
  unfold Known
  simpa only [signed,key,zero_sub] using choose_value test ((Value.const 0).sub k) k

/-- The old polynomial model uses (m+2)^k. Turn this into m^(2*k)
    for the actual Input interface. An empty array needs no case split. -/
theorem input_exponent (h : Bounded (size n) x) :
    ∃ κ : ℕ, ∀ i j, (x i j).natAbs ≤ (size n i)^κ := by
  obtain ⟨k,hk⟩ := h
  refine ⟨2*k,fun i j => ?_⟩
  have b : size n i + 2 ≤ (size n i)^2 := by
    have atLeast : 4 ≤ size n i := by have := j.isLt; unfold size at *; omega
    nlinarith
  rw [pow_mul]
  exact (hk ⟨i,j⟩).trans (Nat.pow_le_pow_left b k)

end
end MinPlusAccess
#print axioms MinPlusAccess.materialize
#print axioms MinPlusAccess.code_known
#print axioms MinPlusAccess.input_exponent
