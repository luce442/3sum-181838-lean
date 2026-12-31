import Submission.MinPlusLocal.Tariff38
import Submission.MinPlusLocal.Cover
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

namespace Cert

def Cell.spans (z : Cell) (r : Vec) : Prop := ∃ u : Vec, (∀ i, 0 ≤ u i) ∧ z.read u = r

theorem Cell.root {r : Vec} (hr : ∀ i, 0 < r i) : Cell.initial.spans r := by
  refine ⟨r,fun i => (hr i).le,?_⟩
  ext i
  fin_cases i <;> simp [Cell.read,Cell.initial,mix]

theorem Cell.rotate {z : Cell} {r : Vec} (h : z.spans r) (j : ℕ) :
    (z.rot j).spans r := by
  obtain ⟨u,hu,rfl⟩ := h
  unfold rot
  split
  · exact ⟨u,hu,rfl⟩
  split
  · refine ⟨![u 1,u 2,u 0],?_,?_⟩
    · intro i; fin_cases i
      · exact hu 1
      · exact hu 2
      · exact hu 0
    · ext i; fin_cases i <;> simp [read,mix] <;> ring
  · refine ⟨![u 2,u 0,u 1],?_,?_⟩
    · intro i; fin_cases i
      · exact hu 2
      · exact hu 0
      · exact hu 1
    · ext i; fin_cases i <;> simp [read,mix] <;> ring

theorem Cell.branch {z : Cell} {r : Vec} (h : z.spans r) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (z.fst p q).spans r ∨ (z.snd p q).spans r := by
  obtain ⟨u,hu,rfl⟩ := h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rcases le_total (u 1 / q) (u 0 / p) with H|H
  · left
    let w := u 1/q
    have hw : (q:ℝ)*w = u 1 := mul_div_cancel₀ _ hq'.ne'
    refine ⟨![u 0-p*w,w,u 2],?_,?_⟩
    · intro i; fin_cases i
      · exact sub_nonneg.mpr ((le_div_iff₀' hp').mp H)
      · exact div_nonneg (hu 1) hq'.le
      · exact hu 2
    · ext i
      fin_cases i <;> simp [read,mix,fst,Ray.plus] <;> rw [← hw] <;> ring
  · right
    let w := u 0/p
    have hw : (p:ℝ)*w = u 0 := mul_div_cancel₀ _ hp'.ne'
    refine ⟨![w,u 1-q*w,u 2],?_,?_⟩
    · intro i; fin_cases i
      · exact div_nonneg (hu 0) hp'.le
      · exact sub_nonneg.mpr ((le_div_iff₀' hq').mp H)
      · exact hu 2
    · ext i
      fin_cases i <;> simp [read,mix,snd,Ray.plus] <;> rw [← hw] <;> ring

theorem atlas_sound (r : Vec) (hr : ∀ i, 0 < r i) (Z : ZhouPlacement)
    (hs : Scene Z (Shape.ofZ r hr)) (t : Plan) (z : Cell) (hz : z.spans r)
    (h : walk z t = true) : Paid Z := by
  induction t generalizing z with
  | tip a k =>
    obtain ⟨u,hu,he⟩ := hz
    exact leaf_paid h u hu r he hr Z hs
  | cut j p q l t il it =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hq⟩,hl⟩,ht⟩ := h
    rcases Cell.branch (Cell.rotate hz j) p q hp hq with H|H
    · exact il _ H hl
    · exact it _ H ht

/-- Universal three-site price bound on the cotangent domain. -/
theorem domain_paid (Z : ZhouPlacement) (r : Vec) (hr : ∀ i, 0 < r i)
    (h : ∀ i, sides (zbSites Z) i ≤ (Shape.ofZ r hr).s i) : Paid Z :=
  atlas_sound r hr Z (scene_ofZ Z r hr h) atlas Cell.initial (Cell.root hr) atlas_ok

end Cert

theorem affordable (Z : ZhouPlacement)
    (hx : dist Z.A Z.B < 1) (hy : dist Z.A Z.C < 1)
    (cop : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (x*y*dist Z.A Z.B + x*z*dist Z.A Z.C + y*z*dist Z.B Z.C) ≤ (x+y+z)^2) :
    Paid Z := by
  by_cases he : dist Z.A Z.B + dist Z.A Z.C ≤ 1
  · refine ⟨Z.A,?_⟩
    rw [dist_self,dist_comm Z.B Z.A]
    linarith only [he,dist_nonneg (x := Z.A) (y := Z.B)]
  · obtain ⟨x,y,z,hx',hy',hz',hb,hc,hd⟩ := zb_domain _ _ _
      (by linarith only [he,hy]) hx (by linarith only [he,hx]) hy (lt_of_not_ge he) cop
    let r : Vec := ![x,y,z]
    have hr (i : Fin 3) : 0 < r i := by
      fin_cases i
      · exact hx'
      · exact hy'
      · exact hz'
    apply Cert.domain_paid Z r hr
    intro i
    rw [Shape.ofZ_side]
    fin_cases i
    · exact (dist_comm Z.C Z.B).le.trans hd
    · exact hb.symm.le
    · exact hc.symm.le

#print axioms MinPlus38.affordable

end MinPlus38
end
