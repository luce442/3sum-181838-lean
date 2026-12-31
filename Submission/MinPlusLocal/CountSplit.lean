/-
  Pairwise disjoint isolation for counts.
  SPDX-License-Identifier: Apache-2.0

  Uses the masks computed by Tao He's Isolation.prepare (Apache-2.0).
  We keep all records not incident to a collision, and send each remaining
  triple to the branch of its first affected column.
-/
import Submission.MinPlusLocal.CountRows
import Submission.Offset.Isolate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open Finset
namespace Boost.Offset.CountRows
open Isolation

section
variable {p n d k : ℕ} (T : Trial n d) (G : Rows p k d)

def clean (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) :=
  S \ removed G S V

def straight := restrict T (clean G T.Ls T.L) (clean G T.Rs T.R) (clean G T.Us T.U)
def nextR := restrict T (clean G T.Ls T.L) (removed G T.Rs T.R) T.Us
def nextU := restrict T (clean G T.Ls T.L) (clean G T.Rs T.R) (removed G T.Us T.U)

def Distinct := Set.InjOn T.l ↑T.Ls ∧ Set.InjOn T.r ↑T.Rs ∧ Set.InjOn T.u ↑T.Us

theorem clean_sub (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) : clean G S V ⊆ S :=
  sdiff_subset

theorem clean_inj (S : Finset (Fin n)) (V : Fin n → Fin d → ℤ) (w : Fin n → ℤ)
    (ok : ∀ a ∈ S, ∀ b ∈ S, V a = V b → w a = w b) (inj : Set.InjOn w ↑S) :
    Set.InjOn (hash G ∘ V) ↑(clean G S V) := by
  intro a ha b hb he
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,_⟩ := mem_sdiff.mp hb
  by_cases same : V a = V b
  · exact inj ha hb (ok a ha b hb same)
  · exact (na (mem_image.mpr ⟨(a,b),mem_clashes.mpr ⟨⟨ha,hb⟩,same,he⟩,rfl⟩)).elim

theorem straight_unique {g : ℕ} (reg : Regular T p g) (dist : Distinct T) :
    Unique (straight T G) G := by
  obtain ⟨fl,fr,fu⟩ := reg.2.2.2.2.2
  exact ⟨clean_inj G _ _ _ fl dist.1, clean_inj G _ _ _ fr dist.2.1,
    clean_inj G _ _ _ fu dist.2.2⟩

theorem straight_regular {g : ℕ} (h : Regular T p g) : Regular (straight T G) p g :=
  restrict_regular T h (clean_sub ..) (clean_sub ..) (clean_sub ..)

theorem nextR_regular {g : ℕ} (h : Regular T p g) : Regular (nextR T G) p g :=
  restrict_regular T h (clean_sub ..) (Prune.removed_sub ..) (Subset.refl _)

theorem nextU_regular {g : ℕ} (h : Regular T p g) : Regular (nextU T G) p g :=
  restrict_regular T h (clean_sub ..) (clean_sub ..) (Prune.removed_sub ..)

theorem restrict_distinct (h : Distinct T) {A B C : Finset (Fin n)}
    (ha : A ⊆ T.Ls) (hb : B ⊆ T.Rs) (hc : C ⊆ T.Us) :
    Distinct (restrict T A B C) :=
  ⟨fun _ hi _ hj he => h.1 (ha hi) (ha hj) he,
   fun _ hi _ hj he => h.2.1 (hb hi) (hb hj) he,
   fun _ hi _ hj he => h.2.2 (hc hi) (hc hj) he⟩

theorem left_distinct (h : Distinct T) : Distinct (left T G) :=
  restrict_distinct T h (Prune.removed_sub ..) (Subset.refl _) (Subset.refl _)

theorem nextR_distinct (h : Distinct T) : Distinct (nextR T G) :=
  restrict_distinct T h (clean_sub ..) (Prune.removed_sub ..) (Subset.refl _)

theorem nextU_distinct (h : Distinct T) : Distinct (nextU T G) :=
  restrict_distinct T h (clean_sub ..) (clean_sub ..) (Prune.removed_sub ..)

/-- Removing an additional subset cannot increase a child volume. -/
theorem smaller_right : volume (nextR T G) ≤ volume (right T G) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card (clean_sub G T.Ls T.L)))

theorem smaller_target : volume (nextU T G) ≤ volume (target T G) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_le_card (clean_sub G T.Ls T.L))
    (card_le_card (clean_sub G T.Rs T.R)))

/-- Pointwise identity, not just a cover. All three collision masks are
    allowed to be true on the same input triple. -/
theorem occurrence_split (z : Fin n) (r : Record n) :
    (if contributes T z r then (1 : ℤ) else 0) =
      (if contributes (straight T G) z r then 1 else 0) +
      ((if contributes (left T G) z r then 1 else 0) +
        ((if contributes (nextR T G) z r then 1 else 0) +
         (if contributes (nextU T G) z r then 1 else 0))) := by
  simp only [contributes, straight, left, nextR, nextU, Isolation.restrict, clean, mem_sdiff]
  by_cases hl : r.1 ∈ removed G T.Ls T.L
  · have h := Prune.removed_sub G T.Ls T.L hl
    simp [hl,h]
  by_cases hr : r.2 ∈ removed G T.Rs T.R
  · have h := Prune.removed_sub G T.Rs T.R hr
    simp [hl,hr,h]
  by_cases hu : z ∈ removed G T.Us T.U
  · have h := Prune.removed_sub G T.Us T.U hu
    simp [hl,hr,hu,h]
  simp [hl,hr,hu]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem total_split (z : Fin n) :
    total T z = total (straight T G) z +
      (total (left T G) z + (total (nextR T G) z + total (nextU T G) z)) := by
  simp only [total, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => occurrence_split T G z r

end

section
variable {I : Type} {n d k : I → ℕ} {e : I → Val}
    {S R : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
    {w : ∀ i, Fin (n i) → ℤ}

theorem complement_feed (hs : Feed n d e S V w) (hr : Feed n d e R V w) :
    Feed n d e (fun i => S i \ R i) V w := by
  refine ⟨?_,hs.digit,hs.small,hs.mode,hs.poly⟩
  apply (hs.mask.and hr.mask.not).congr
  intro j
  simp only [mem_sdiff]
  split_ifs <;> rfl

/-- The disjoint branches require no further calls to the grouping oracle. -/
theorem prepare_counts {p : ℕ} [Fact p.Prime]
    (T : ∀ i, Trial (n i) (d i)) (G : ∀ i, Rows p (k i) (d i))
    (ht : Ready n d e T) (hg : MatrixOK n d e k G) :
    ∃ env : I → Val, Can n e n env ∧ Fast n env e ∧
      Ready n d env (fun i => straight (T i) (G i)) ∧
      Ready n d env (fun i => left (T i) (G i)) ∧
      Ready n d env (fun i => nextR (T i) (G i)) ∧
      Ready n d env (fun i => nextU (T i) (G i)) := by
  obtain ⟨env,ce,he,_,hl,hr,hu⟩ := prepare T G ht hg
  have h := ht.pull id he
  have l := complement_feed h.left hl.left
  have r := complement_feed h.right hr.right
  have u := complement_feed h.target hu.target
  exact ⟨env,ce,he,⟨h.short,h.width,l,r,u⟩,hl,⟨h.short,h.width,l,hr.right,h.target⟩,
    ⟨h.short,h.width,l,r,hu.target⟩⟩

end
end Boost.Offset.CountRows

#print axioms Boost.Offset.CountRows.straight_unique
#print axioms Boost.Offset.CountRows.total_split
#print axioms Boost.Offset.CountRows.prepare_counts
