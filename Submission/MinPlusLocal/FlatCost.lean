/-
  Time budget for emitting the contiguous output format.
  Includes the last unused marker; it makes the subsequent copy safe.
-/
import Submission.MinPlusLocal.Flat
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
open Boost MinPlusLayout MinPlusAccess MinPlusTime MinPlusResult MinPlusArrays

namespace MinPlusFlat
variable {I : Type} {n : I → ℕ} {e : I → Val}

theorem fast_pos {N idx : I → ℕ} (f : FastN n e idx) (p : Poly n idx)
    (fn : FastN n e N) (pn : Poly n N) :
    FastN n e (fun i => (4*(idx i/3/2)+2+(idx i/3)%2) % N i) := by
  have a := f.div (.const 3) p (.const 3)
  have pa : Poly n (fun i => idx i / 3) := p.mono fun _ => Nat.div_le_self ..
  have b := a.div (.const 2) pa (.const 2)
  have pb : Poly n (fun i => idx i / 3 / 2) := pa.mono fun _ => Nat.div_le_self ..
  have c := a.mod (.const 2) pa (.const 2)
  have pc : Poly n (fun i => idx i / 3 % 2) :=
    (Poly.const 2).mono fun _ => (Nat.mod_lt _ (by decide)).le
  exact ((((FastN.const 4).mul b).add (.const 2)).add c).mod fn
    ((((Poly.const 4).mul pb).add (.const 2)).add pc) pn

theorem marker_fast (κ : ℕ) (n : I → ℕ) (e : I → Val) :
    FastZ n e (fun i => mark κ (n i)) := by
  have f : FastN n e n := Can.size
  simpa only [mark,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using
    ((f.add (.const 2)).pow (.const (κ+1)) (.const _)).cast

theorem write_flat (κ : ℕ) (y : ∀ i, Result (n i)) :
    Can (size n) (fun i => (y i).table) (size n) (fun i => array (flat κ (y i))) := by
  let N := size n
  let e i := (y i).table
  let len i := 3*N i
  let v := (Sigma.fst : Idx len → I)
  have fl : FastN N e len := (FastN.const 3).mul Can.size
  have pl : Poly N len := (Poly.const 3).mul (Poly.self N)
  have idx : FastN (N ∘ v) (ext e len) (fun j => j.2.val) := FastN.idx
  have fn : FastN (N ∘ v) (ext e len) (N ∘ v) := Can.size
  have pn := (Poly.self N).comp v
  have pos : FastN (N ∘ v) (ext e len) (fun j => (position (n := n j.1) j.2).val) :=
    fast_pos idx pl.index fn pn
  have read (f : Vector n) (h : Fast N e (fun i => array (f i))) :
      FastZ (N ∘ v) (ext e len) (fun j => f j.1 (position j.2)) :=
    Fast.get (len := N ∘ v) (f := fun j k => Val.num (f j.1 k))
      (Fast.extend h len) (fun j => position j.2) pos pn
  have values := read (fun i => (y i).value) (Can.fst _ _)
  have first := read (fun i => (y i).first) (Fast.fst (Can.snd _ _))
  have ways := read (fun i => (y i).ways) (Fast.snd (Can.snd _ _))
  have rem := idx.mod (.const 3) pl.index (.const 3)
  have prem : Poly (N ∘ v) (fun j => j.2.val % 3) :=
    (Poly.const 3).mono fun _ => (Nat.mod_lt _ (by decide)).le
  have isA := rem.eq (.const 0) prem (.const 0)
  have isB := rem.eq (.const 1) prem (.const 1)
  have stop := (idx.add (.const 1)).eq (Fast.extend fl len) (pl.index.add (.const 1)) (pl.comp v)
  have entries : FastZ (N ∘ v) (ext e len) (fun j => flat κ (y j.1) j.2) :=
    stop.iteZ (marker_fast _ _ _) (isA.iteZ values (isB.iteZ first ways))
  have calcTable := Can.tabBound (b := fun _ => 1) pl fl
    (fun i j => Val.num (flat κ (y i) j)) (fun _ => Nat.one_pos) (Fast.any entries _)
  apply calcTable.mono
  simpa only [len,N,Nat.mul_one] using (Within.mul (g := size n) (Slow.const (n := size n) 3))

theorem emit {r : ℚ} (hr : 1 < r) (h : SolvesArrays r) (κ : ℕ) :
    ∃ y : ∀ u : InputArrays κ, Result u.n,
    (∀ u, Spec u (y u)) ∧
    Runs r (fun u : InputArrays κ => 4*u.n) (fun u => array (packed u))
      (fun u => array (flat κ (y u))) := by
  obtain ⟨y,ok,run⟩ := h κ
  exact ⟨y,ok,run.serial (linear hr (write_flat (n := InputArrays.n) κ y))⟩

end MinPlusFlat
#print axioms MinPlusFlat.write_flat
#print axioms MinPlusFlat.emit
