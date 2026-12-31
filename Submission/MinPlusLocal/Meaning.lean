/-
  A second reading of the public machine specification, independent of the
  algorithmic derivation. A valid memory must contain the usual finite-set
  minimum, least minimizing left index and number of minimizing pairs.
-/
import Submission.MinPlusLocal.Memory
import Mathlib.Data.Finset.Max

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
open Finset MinPlusMemory
namespace MinPlusMeaning

variable {n : ℕ}

def diagonal (n k : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1.val + p.2.val = k)

def costs (x : Arrays n) (k : ℕ) : Finset ℤ :=
  (diagonal n k).image (fun p => x.1 p.1 + x.2 p.2)

def winners (x : Arrays n) (k : ℕ) (v : ℤ) : Finset (Fin n × Fin n) :=
  (diagonal n k).filter (fun p => x.1 p.1 + x.2 p.2 = v)

def indices (x : Arrays n) (k : ℕ) (v : ℤ) : Finset ℤ :=
  (winners x k v).image (fun p => (p.1.val : ℤ))

theorem series_eq (x : Fin n → ℤ) (i : Fin n) : series x i.val = x i := by
  simp [series]

theorem defined (x : Arrays n) (k : ℕ) (hk : k < 2*n-1) : (costs x k).Nonempty := by
  obtain ⟨s⟩ := MinPlusScaling.present (n := n) ⟨k,by omega⟩ (by simp; omega)
  exact ⟨_,mem_image.mpr ⟨s.val,mem_filter.mpr ⟨mem_univ _,s.property⟩,rfl⟩⟩

theorem has_index (x : Arrays n) (k : ℕ) (v : ℤ) (hv : v ∈ costs x k) :
    (indices x k v).Nonempty := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp hv
  exact ⟨_,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,eq⟩,rfl⟩⟩

def best (x : Arrays n) (k : ℕ) (hk : k < 2*n-1) := (costs x k).min' (defined x k hk)
def least (x : Arrays n) (k : ℕ) (hk : k < 2*n-1) :=
  (indices x k (best x k hk)).min' (has_index x k _ (min'_mem _ (defined x k hk)))

/-- The memory convention gives ordinary finite minima. All k satisfying
    0 <= k < 2*n-1 are included, even at both ends of the range. -/
theorem canonical (x : Arrays n) (out : ℕ → ℤ)
    (correct : convolution.output (n := n) x out) (k : ℕ) (hk : k < 2*n-1) :
    out (3*k) = best x k hk ∧ out (3*k+1) = least x k hk ∧
      out (3*k+2) = ((winners x k (best x k hk)).card : ℤ) := by
  change MinPlusFlat.Answer n (series x.1) (series x.2) out at correct
  obtain ⟨low,⟨i,j,hi,hj,ij,eq,first⟩,small,count⟩ :=
    correct ⟨k,by omega⟩ (by simp; omega)
  let p : Fin n × Fin n := (⟨i,hi⟩,⟨j,hj⟩)
  have hd : p ∈ diagonal n k := mem_filter.mpr ⟨mem_univ _,ij⟩
  have hp : x.1 p.1 + x.2 p.2 = out (3*k) := by
    rw [← series_eq x.1 p.1,← series_eq x.2 p.2]
    exact eq
  have value : out (3*k) = best x k hk := by
    symm
    apply (Finset.min'_eq_iff _ _ _).mpr
    refine ⟨mem_image.mpr ⟨p,hd,hp⟩,?_⟩
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    have b := low q.1.val q.2.val q.1.isLt q.2.isLt (mem_filter.mp hq).2
    simpa only [series_eq] using b
  have winner : p ∈ winners x k (best x k hk) :=
    mem_filter.mpr ⟨hd,hp.trans value⟩
  refine ⟨value,?_,?_⟩
  · symm
    apply (Finset.min'_eq_iff _ _ _).mpr
    refine ⟨mem_image.mpr ⟨p,winner,first.symm⟩,?_⟩
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    obtain ⟨hdiag,optimal⟩ := mem_filter.mp hq
    refine small _ _ q.1.isLt q.2.isLt (mem_filter.mp hdiag).2 ?_
    rw [series_eq,series_eq,optimal]
    exact value.symm
  · refine count.trans ?_
    apply congrArg Int.ofNat
    apply congrArg Finset.card
    apply Finset.ext
    intro q
    simpa only [MinPlusLayout.matching,winners,diagonal,mem_filter,mem_univ,
      true_and,series_eq] using
      (show (q.1.val+q.2.val=k ∧ x.1 q.1+x.2 q.2=out (3*k)) ↔
        (q.1.val+q.2.val=k ∧ x.1 q.1+x.2 q.2=best x k hk) by rw [value])

theorem unique_cells (x : Arrays n) (f g : ℕ → ℤ)
    (hf : convolution.output (n := n) x f) (hg : convolution.output (n := n) x g)
    (j : ℕ) (hj : j < 3*(2*n-1)) : f j = g j := by
  have h : j/3 < 2*n-1 := by omega
  obtain ⟨f0,f1,f2⟩ := canonical x f hf _ h
  obtain ⟨g0,g1,g2⟩ := canonical x g hg _ h
  rcases (show j = 3*(j/3) ∨ j = 3*(j/3)+1 ∨ j = 3*(j/3)+2 by omega) with h0|h1|h2
  · exact (congrArg f h0).trans ((f0.trans g0.symm).trans (congrArg g h0.symm))
  · exact (congrArg f h1).trans ((f1.trans g1.symm).trans (congrArg g h1.symm))
  · exact (congrArg f h2).trans ((f2.trans g2.symm).trans (congrArg g h2.symm))

end MinPlusMeaning
#print axioms MinPlusMeaning.canonical
#print axioms MinPlusMeaning.unique_cells
