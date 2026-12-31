/-
  All-target exact 3SUM on the upstream Trial interface.
  SPDX-License-Identifier: Apache-2.0

  The choice of both linear maps follows Tao He's Paired.lean and
  Isolate.lean. Rows contain integer counts. Recursive masks are disjoint,
  preserving each original target index throughout the calculation.
-/
import Submission.MinPlusLocal.CountSplit
import Submission.Offset.Paired

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open scoped Classical
open Finset
namespace Boost.Offset.CountRows

def IsolatedCounts (p g : ℕ) [Fact p.Prime] (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {I : Type} {n d k s t : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (H : ∀ i, Rows p (k i) (d i)), Ready n d e T → MatrixOK n d e k H → Short n s →
    FastN n e s → (∀ i, P (n i) (d i) (k i) (s i) (t i)) → (∀ i, Regular (T i) p g) →
    (∀ i, Unique (T i) (H i)) → Can n e t (fun i => table (T i))

open Joint in
theorem isolated_counts (p g m a b w c B : ℕ) [Fact p.Prime]
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hdet : (2*m).factorial*g^(2*m) < p)
    (hsafe : ∀ n d k s t, P n d k s t → k = (a+b+w)*s ∧ 0 < t ∧
      (2*p)^(c*s)*(n*p^((a+b)*s)*(p^(w*s))^m*d^(2*m)*((2*m).factorial*g^(2*m))^2) < (p^m)^(c*s))
    (bsize : ∀ n d s t, P n d ((a+b+w)*s) s t →
        n ≤ B^s ∧ p^(w*s)*B^s ≤ t ∧ n*p^((a+b)*s) ≤ t)
    (hB : 0 < B)
    (oracle : JointOracle (Bridge.Head p a b) (Bridge.Block p w) (Bridge.Block p c) B) :
    IsolatedCounts p g P := by
  have batch : BatchOK p g (a+b) w c P := Joint.Final.batch_ok p g a b w c B P bsize hB oracle
  intro I n d k s t e T H ht hh ss fs hp hr hu
  have hk : k = fun i => (a+b+w)*s i := funext fun i => (hsafe _ _ _ _ _ (hp i)).1
  subst k
  obtain ⟨M,ok⟩ := menu_exists p m
  let G := fun i => PaSearch.rows (T i) (H i) (M (d i)) (c*s i)
  have htime := fun i => (hsafe _ _ _ _ _ (hp i)).2.1
  have matrix_can := PaSearch.rows_can ok batch T H ht hh ss fs htime hp hr hu
  let env := fun i => (e i).pair (matrix (G i))
  have hx : Fast n env e := Can.fst _ _
  have ht' : Ready n d env T := ht.pull id hx
  have hh' : MatrixOK n d env (fun i => (a+b+w)*s i) H := hh.pull id hx
  have fs' : FastN n env s := Fast.comp hx fs
  have hg : MatrixOK n d env (fun i => c*s i) G :=
    ⟨ss.mul c,(FastN.const c).mul fs',Can.snd _ _⟩
  have hz (i : I) : potential (T i) (H i) (G i) m = 0 :=
    PaSearch.rows_spec _ _ _ hdet (hr i).1 (hu i) (hsafe _ _ _ _ _ (hp i)).2.2
  have budget := fun i => bsize _ _ _ _ (hp i)
  exact Tensor.serial (Tensor.keep matrix_can) (joint_counts m g oracle hB T H G ht' hh'
    hg ss fs' (fun _ => le_rfl) (fun i => (budget i).1) (fun i => (budget i).2.1)
    (fun i => (budget i).2.2) hr hu hz)

section
variable {I : Type} {n t : I → ℕ} {e : I → Val}

def numbers {m : ℕ} (f : Fin m → ℤ) := Val.tab fun j => .num (f j)

theorem make_numbers (f : ∀ i, Fin (n i) → ℤ) (hn : ∀ i, n i ≤ t i)
    (h : FastZ (n ∘ Sigma.fst) (ext e n) (fun z => f z.1 z.2)) :
    Can n e t (fun i => numbers (f i)) := by
  apply (Can.tabBound (b := fun _ => 1) (Poly.self n) Can.size
    (fun i j => .num (f i j)) (fun _ => Nat.one_pos) (Fast.any h _)).le
  simpa using hn

theorem get_numbers {f : ∀ i, Fin (n i) → ℤ} (h : Fast n e (fun i => numbers (f i))) :
    FastZ (n ∘ Sigma.fst) (ext e n) (fun z => f z.1 z.2) := by
  let v := (Sigma.fst : Idx n → I)
  exact Fast.get (len := n ∘ v) (f := fun z k => Val.num (f z.1 k))
    (Fast.extend h n) (fun z => z.2) FastN.idx ((Poly.self n).comp v)

theorem add_numbers (f g : ∀ i, Fin (n i) → ℤ) (hn : ∀ i, n i ≤ t i)
    (cf : Can n e t (fun i => numbers (f i))) (cg : Can n e t (fun i => numbers (g i))) :
    Can n e t (fun i => numbers (fun j => f i j + g i j)) := by
  refine Tensor.serial (Tensor.parallel cf cg) (make_numbers _ hn ?_)
  exact (get_numbers (f := f) (Can.fst _ _)).add (get_numbers (f := g) (Can.snd _ _))

end

open Isolation
section
variable {p g : ℕ} [Fact p.Prime] {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {I : Type} {n d k s t : I → ℕ} {e : I → Val}

omit [Fact p.Prime] in
theorem combine_counts (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (k i) (d i))
    (nt : ∀ i, n i ≤ t i)
    (ma : Can n e t (fun i => table (straight (T i) (G i))))
    (le : Can n e t (fun i => table (left (T i) (G i))))
    (ri : Can n e t (fun i => table (nextR (T i) (G i))))
    (ta : Can n e t (fun i => table (nextU (T i) (G i)))) :
    Can n e t (fun i => table (T i)) := by
  have rt := add_numbers (fun i => total (nextR (T i) (G i)))
    (fun i => total (nextU (T i) (G i))) nt ri ta
  have lrt := add_numbers (fun i => total (left (T i) (G i))) _ nt le rt
  apply (add_numbers (fun i => total (straight (T i) (G i))) _ nt ma lrt).congr
  intro i
  apply congrArg Val.tab
  funext z
  exact congrArg Val.num (total_split (T i) (G i) z).symm

theorem recurse_counts (iso : IsolatedCounts p g P) (hp : 2*g < p) (R : ℕ) (b : I → ℕ)
    (sk : Short n k) (ss : Short n s) (pred : ∀ i, P (n i) (d i) (k i) (s i) (t i))
    (nt : ∀ i, n i ≤ t i) (safe : ∀ i, n i * 8^(k i) * b i ≤ p^(k i))
    (T : ∀ i, Trial (n i) (d i)) (ht : Ready n d e T) (fk : FastN n e k) (fs : FastN n e s)
    (reg : ∀ i, Regular (T i) p g) (distinct : ∀ i, Distinct (T i))
    (size : ∀ i, volume (T i) < b i ^ R) :
    Can n e t (fun i => table (T i)) := by
  induction R generalizing e T with
  | zero =>
    apply make_numbers (fun i => total (T i)) nt
    apply (Can.const 0).congr
    intro z
    have none (r : Record (n z.1)) : ¬contributes (T z.1) z.2 r := by
      rintro ⟨hu,hl,hr,he⟩
      have pos := volume_pos (T z.1) ⟨r.1,hl,r.2,hr,z.2,hu,he⟩
      have small := size z.1
      rw [pow_zero] at small
      omega
    simp [total,none]
  | succ r ih =>
    obtain ⟨M,ok⟩ := menu_exists p 1
    let G := fun i => Isolation.rows (T i) (M (d i)) (k i)
    let init := fun i => (e i).pair (matrix (G i))
    have ci : Can n e n init := Tensor.keep (Isolation.rows_can ok T ht sk fk)
    have hi : Fast n init e := Can.fst _ _
    have hg : MatrixOK n d init k G := ⟨sk,Fast.comp hi fk,Can.snd _ _⟩
    obtain ⟨env,ce,he,hm,hl,hr,hu⟩ := prepare_counts T G (ht.pull id hi) hg
    have back := Fast.comp he hi
    have fk' := Fast.comp back fk
    have fs' := Fast.comp back fs
    have small := fun i => next_volume (T i) (G i) (size i)
      (shrink (T i) (M (d i)) hp (reg i) _ _ (safe i))
    refine Tensor.serial ((Tensor.serial ci ce).le nt) (combine_counts T G nt ?_ ?_ ?_ ?_)
    · exact iso _ G hm (hg.pull id he) ss fs' pred
        (fun i => straight_regular _ _ (reg i)) (fun i => straight_unique _ _ (reg i) (distinct i))
    · exact ih _ hl fk' fs' (fun i => regular_left _ _ (reg i))
        (fun i => left_distinct _ _ (distinct i)) (fun i => (small i).1)
    · exact ih _ hr fk' fs' (fun i => nextR_regular _ _ (reg i))
        (fun i => nextR_distinct _ _ (distinct i))
        (fun i => (smaller_right _ _).trans_lt (small i).2.1)
    · exact ih _ hu fk' fs' (fun i => nextU_regular _ _ (reg i))
        (fun i => nextU_distinct _ _ (distinct i))
        (fun i => (smaller_target _ _).trans_lt (small i).2.2)

/-- Every position of the output is the number of matching pairs for its
    own scalar key, or zero when masked out. -/
theorem all_counts (iso : IsolatedCounts p g P) (R : ℕ) (hp : 2*g < p)
    (T : ∀ i, Trial (n i) (d i)) (ht : Ready n d e T)
    (sk : Short n k) (fk : FastN n e k) (ss : Short n s) (fs : FastN n e s)
    (pred : ∀ i, P (n i) (d i) (k i) (s i) (t i)) (reg : ∀ i, Regular (T i) p g)
    (dist : ∀ i, Distinct (T i))
    (nt : ∀ i, n i ≤ t i) (safe : ∀ i, ∃ b, n i * 8^(k i) * b ≤ p^(k i) ∧ (n i)^3 < b^R) :
    Can n e t (fun i => table (T i)) := by
  choose b hb hv using safe
  exact recurse_counts iso hp R b sk ss pred nt hb T ht fk fs reg dist
    (fun i => (volume_le _).trans_lt (hv i))

end
end Boost.Offset.CountRows

#print axioms Boost.Offset.CountRows.isolated_counts
#print axioms Boost.Offset.CountRows.combine_counts
#print axioms Boost.Offset.CountRows.all_counts
