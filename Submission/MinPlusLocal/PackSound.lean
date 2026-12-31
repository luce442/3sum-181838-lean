import Submission.MinPlusLocal.Packing
import Submission.Egret.ModCkKron
import Submission.MinPlusLocal.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Based on ModCkKron in josephbebel/3sum-egret-transfer,
   dbba2b556222d784632faf652b020c89a65c78e5. Parameterized the
   block width to accommodate homogeneous forms up to degree 30. -/
namespace Kron
open APSPResearch.Modular.Ck MvPolynomial Finset
def wide_kpt (B W : ℕ) : Fin 3 → ℤ := ![2 ^ (B * W), 2 ^ W, 1]

noncomputable def wide_alpha (B d f : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (f / B) + Finsupp.single 1 (f % B) + Finsupp.single 2 (d - f / B - f % B)

/-- field `f` coefficient of a degree-`d` form. -/
noncomputable def wide_gc (B d : ℕ) (G : P3) (f : ℕ) : ℤ :=
  if f / B + f % B ≤ d then G.coeff (wide_alpha B d f) else 0

theorem wide_eq_alpha (B : ℕ) {d : ℕ} (hd : d < B) {α : Fin 3 →₀ ℕ} (hα : α 0 + α 1 + α 2 = d) :
    α = wide_alpha B d (B * α 0 + α 1) := by
  have h0 : α 0 < B := by omega
  have h1 : α 1 < B := by omega
  have e0 : (B * α 0 + α 1) / B = α 0 := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega : α 1 < B),Nat.add_zero]
  have e1 : (B * α 0 + α 1) % B = α 1 := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : α 1 < B)]
  ext i
  fin_cases i <;> simp [wide_alpha, e0, e1] <;> omega

theorem pos_bound {d B : ℕ} (hd : d < B) {α : Fin 3 →₀ ℕ}
    (h : α 0 + α 1 + α 2 = d) : B*α 0 + α 1 < B*B := by
  have h0 : α 0 + 1 ≤ B := by omega
  have h1 := Nat.mul_le_mul_left B h0
  rw [Nat.mul_add,Nat.mul_one] at h1
  omega

theorem wide_eval_kpt (B W d : ℕ) (hd : d < B) (G : P3) (hG : G.IsHomogeneous d) :
    eval (wide_kpt B W) G = ∑ f ∈ range (B*B), wide_gc B d G f * 2 ^ (W * f) := by
  classical
  rw [eval_eq']
  have hdeg : ∀ α ∈ G.support, α 0 + α 1 + α 2 = d := by
    intro α hα
    have := hG (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hprod : ∀ α ∈ G.support, ∏ i, wide_kpt B W i ^ α i = (2 : ℤ) ^ (W * (B * α 0 + α 1)) := by
    intro α _
    simp only [Fin.prod_univ_three, wide_kpt]
    simp
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [Finset.sum_congr rfl (fun α hα => by rw [hprod α hα])]
  have hmaps : ∀ α ∈ G.support, (fun α : Fin 3 →₀ ℕ => B * α 0 + α 1) α ∈ range (B*B) := by
    intro α hα; exact mem_range.mpr (pos_bound hd (hdeg α hα))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro f hf
  have key : ∀ α ∈ G.support, B * α 0 + α 1 = f → α = wide_alpha B d f ∧ f / B + f % B ≤ d := by
    intro α hα hφ
    have h := hdeg α hα
    subst hφ
    refine ⟨wide_eq_alpha B hd h, ?_⟩
    rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega : α 1 < B),
      Nat.mod_eq_of_lt (by omega : α 1 < B)]
    omega
  by_cases hc : f / B + f % B ≤ d
  · have hφ : B * (wide_alpha B d f) 0 + (wide_alpha B d f) 1 = f := by simpa [wide_alpha] using Nat.div_add_mod f B
    rw [Finset.sum_eq_single (wide_alpha B d f)]
    · simp only [wide_gc, if_pos hc]
      rw [hφ]
    · intro b hb hne
      simp only [mem_filter] at hb
      exact absurd (key b hb.1 hb.2).1 hne
    · intro hn
      by_cases h0 : G.coeff (wide_alpha B d f) = 0
      · simp [wide_gc, hc, h0]
      · exfalso; apply hn
        simp only [mem_filter, mem_support_iff]
        exact ⟨h0, hφ⟩
  · have : (G.support.filter fun α : Fin 3 →₀ ℕ => B * α 0 + α 1 = f) = ∅ := by
      ext α; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact absurd (key α h1 h2).2 hc
      · intro h; simp at h
    rw [this]; simp [wide_gc, hc]

theorem wide_abs_gc_le (B d : ℕ) (G : P3) (f : ℕ) : (wide_gc B d G f).natAbs ≤ l1 G := by
  classical
  unfold wide_gc
  split_ifs
  · by_cases h : G.coeff (wide_alpha B d f) = 0
    · simp [h]
    · exact Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_support_iff.mpr h)
  · simp

theorem wide_leaf_coeff_nonneg (B W d : ℕ) (hW : 1 ≤ W) (hd : d < B) (G : P3) (hG : G.IsHomogeneous d)
    (hl : l1 G < 2 ^ (W - 1))
    (h : ((eval (wide_kpt B W) G + (biasN W (B*B) : ℤ)).toNat &&& biasN W (B*B)) = biasN W (B*B)) :
    ∀ α, 0 ≤ G.coeff α := by
  classical
  have hlt : ∀ f, |wide_gc B d G f| < 2 ^ (W - 1) := by
    intro f
    have := wide_abs_gc_le B d G f
    have h2 : (wide_gc B d G f).natAbs < 2 ^ (W - 1) := lt_of_le_of_lt this hl
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hy0 : ∀ f, 0 ≤ wide_gc B d G f + 2 ^ (W - 1) := by
    intro f; have := hlt f; rw [abs_lt] at this; linarith [this.1]
  let y : ℕ → ℕ := fun f => (wide_gc B d G f + 2 ^ (W - 1)).toNat
  have hy : ∀ f, (y f : ℤ) = wide_gc B d G f + 2 ^ (W - 1) := fun f => Int.toNat_of_nonneg (hy0 f)
  have hyW : ∀ f, y f < 2 ^ W := by
    intro f
    have := hlt f; rw [abs_lt] at this
    have h3 : (y f : ℤ) < 2 ^ W := by
      rw [hy]
      have : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; linarith [this]
    exact_mod_cast h3
  have hsum : (eval (wide_kpt B W) G + (biasN W (B*B) : ℤ)) = (Sdig W y (B*B) : ℤ) := by
    rw [wide_eval_kpt B W d hd G hG, biasN_eq W (B*B) hW]
    unfold Sdig
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    rw [hy]; ring
  have hY : (eval (wide_kpt B W) G + (biasN W (B*B) : ℤ)).toNat = Sdig W y (B*B) := by
    rw [hsum]; exact Int.toNat_natCast _
  rw [hY] at h
  have hd2 := digits_top W (B*B) hW y hyW _ rfl h
  intro α
  by_cases hα : G.coeff α = 0
  · simp [hα]
  have hsup : α ∈ G.support := mem_support_iff.mpr hα
  have hdeg : α 0 + α 1 + α 2 = d := by
    have := hG (mem_support_iff.mp hsup)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hf : B * α 0 + α 1 < (B*B) := pos_bound hd hdeg
  have h1 := hd2 _ hf
  have h3 : (2 : ℤ) ^ (W - 1) ≤ y (B * α 0 + α 1) := by exact_mod_cast h1
  rw [hy] at h3
  have h4 : 0 ≤ wide_gc B d G (B * α 0 + α 1) := by linarith
  have e0 : (B * α 0 + α 1) / B = α 0 := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega : α 1 < B),Nat.add_zero]
  have e1 : (B * α 0 + α 1) % B = α 1 := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : α 1 < B)]
  have hc : (B * α 0 + α 1) / B + (B * α 0 + α 1) % B ≤ d := by omega
  unfold wide_gc at h4
  rw [if_pos hc, ← wide_eq_alpha B hd hdeg] at h4
  exact h4


end Kron

namespace Cert
open APSPResearch.Modular.Ck MvPolynomial Kron

/-- Meaning of a packed integer at one simplex point. It represents the
value of a homogeneous polynomial and an independent coefficient bound. -/
def Enc (W t : ℕ) (u : Vec) (d : ℕ) (a : Code) (x : ℝ) : Prop :=
  ∃ f : P3, f.IsHomogeneous d ∧ l1 f ≤ a.size ∧
    eval (wide_kpt (t+1) W) f = a.val ∧ eval₂ (Int.castRingHom ℝ) u f = x

namespace Enc
variable {W t : ℕ} {u : Vec} {d e : ℕ} {a b : Code} {x y : ℝ}

theorem add (ha : Enc W t u d a x) (hb : Enc W t u d b y) :
    Enc W t u d (a+b) (x+y) := by
  obtain ⟨f,hf,h1,h2,h3⟩ := ha
  obtain ⟨g,hg,k1,k2,k3⟩ := hb
  exact ⟨f+g,hf.add hg,(l1_add_le _ _).trans (Nat.add_le_add h1 k1),
    by rw [map_add,h2,k2]; rfl,by rw [eval₂_add,h3,k3]⟩

theorem sub (ha : Enc W t u d a x) (hb : Enc W t u d b y) :
    Enc W t u d (a-b) (x-y) := by
  obtain ⟨f,hf,h1,h2,h3⟩ := ha
  obtain ⟨g,hg,k1,k2,k3⟩ := hb
  exact ⟨f-g,hf.sub hg,(l1_sub_le _ _).trans (Nat.add_le_add h1 k1),
    by rw [map_sub,h2,k2]; rfl,by rw [eval₂_sub,h3,k3]⟩

theorem mul (ha : Enc W t u d a x) (hb : Enc W t u e b y) :
    Enc W t u (d+e) (a*b) (x*y) := by
  obtain ⟨f,hf,h1,h2,h3⟩ := ha
  obtain ⟨g,hg,k1,k2,k3⟩ := hb
  exact ⟨f*g,hf.mul hg,(l1_mul_le _ _).trans (Nat.mul_le_mul h1 k1),
    by rw [map_mul,h2,k2]; rfl,by rw [eval₂_mul,h3,k3]⟩

theorem sq (ha : Enc W t u d a x) : Enc W t u (d+d) a.sq (x^2) := by
  rw [pow_two]; exact ha.mul ha

theorem scale (ha : Enc W t u d a x) (n : ℤ) :
    Enc W t u d (Code.scale n a) (n*x) := by
  obtain ⟨f,hf,h1,h2,h3⟩ := ha
  have hc : (n:P3) = C n := (map_intCast (C : ℤ →+* P3) n).symm
  have hh : (n:P3).IsHomogeneous 0 := by rw [hc]; exact isHomogeneous_C _ _
  refine ⟨(n:P3)*f,by simpa using hh.mul hf,(l1_mul_le _ _).trans
    (Nat.mul_le_mul (l1_intCast_le n) h1),?_,?_⟩
  · rw [map_mul,map_intCast,h2]; rfl
  · rw [eval₂_mul,h3,hc,eval₂_C]; rfl

theorem nonneg (ha : Enc W t u d a x) (hW : 1 ≤ W) (hd : d ≤ t)
    (hu : ∀ i, 0 ≤ u i) (hok : a.ok W t = true) : 0 ≤ x := by
  obtain ⟨f,hf,h1,h2,h3⟩ := ha
  have he : Code.bias W t = biasN W ((t+1)*(t+1)) := by
    unfold Code.bias biasN
    rw [pow_mul]
  simp only [Code.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,he,← h2] at hok
  have hcf := wide_leaf_coeff_nonneg (t+1) W d hW (by omega) f hf (h1.trans_lt hok.1) hok.2
  rw [← h3,eval₂_eq]
  refine Finset.sum_nonneg fun m _ => mul_nonneg (Int.cast_nonneg (hcf m)) ?_
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _
end Enc
end Cert

namespace Cert
open APSPResearch.Modular.Ck MvPolynomial Kron

def mix (u : Vec) (a b c : ℕ) : ℝ := a*u 0 + b*u 1 + c*u 2

def Cell.read (z : Cell) (u : Vec) : Vec :=
  ![mix u z.x.x z.y.x z.z.x, mix u z.x.y z.y.y z.z.y, mix u z.x.z z.y.z z.z.z]

theorem enc_linear (W t : ℕ) (u : Vec) (a b c : ℕ) :
    Enc W t u 1 (Code.linear W t a b c) (mix u a b c) := by
  let f (n : ℕ) (i : Fin 3) : P3 := (n:P3)*X i
  have hf (n : ℕ) (i : Fin 3) : (f n i).IsHomogeneous 1 := by
    have h : (n:P3) = C (n:ℤ) := by simp
    unfold f; rw [h]
    exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have hl (n : ℕ) (i : Fin 3) : l1 (f n i) ≤ n := by
    have hc : l1 (n:P3) ≤ n := by simpa using l1_intCast_le (n:ℤ)
    exact (l1_mul_le _ _).trans ((Nat.mul_le_mul hc (l1_X_le i)).trans (by simp))
  refine ⟨f a 0+f b 1+f c 2,((hf _ _).add (hf _ _)).add (hf _ _),?_,?_,?_⟩
  · exact (l1_add_le _ _).trans (Nat.add_le_add
      ((l1_add_le _ _).trans (Nat.add_le_add (hl _ _) (hl _ _))) (hl _ _))
  · simp [Code.linear,f,wide_kpt]
  · simp [mix,f]

theorem enc_pack (W t : ℕ) (z : Cell) (u : Vec) :
    Enc W t u 1 (Code.pack W t z).x (z.read u 0) ∧
    Enc W t u 1 (Code.pack W t z).y (z.read u 1) ∧
    Enc W t u 1 (Code.pack W t z).z (z.read u 2) :=
  ⟨enc_linear W t u _ _ _,enc_linear W t u _ _ _,enc_linear W t u _ _ _⟩
end Cert

end MinPlus38
end
