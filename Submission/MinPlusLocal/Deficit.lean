import Submission.MinPlusLocal.Profile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

theorem fin_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    zbThird i j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | rfl

theorem sum_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Vec) : ∑ a, f a = f i + f j + f k := by
  rw [zb_sum_three i j hij, fin_three hij hik hjk]

theorem prod_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Vec) : f 0*f 1*f 2 = f i*f j*f k := by
  have he : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext a; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  have he' : (∏ a, f a) = f i*f j*f k := by
    rw [he,Finset.prod_insert,Finset.prod_insert,Finset.prod_singleton,mul_assoc]
    · simpa using hjk
    · simp [hij,hik]
  simpa only [Fin.prod_univ_three] using he'

theorem gram_row {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m r d : Vec) (hs : m ∈ simplex3) (hk : 0 < m k) :
    let F := ∑ a, m a*r a^2
    r i ^ 2 + F =
      m j*d k^2 + m k*(d j^2 - 2*zbD m r d i / m k) := by
  intro F
  have H : m i + m j + m k = 1 := (sum_three hij hik hjk m).symm.trans hs.2
  rw [mul_sub (m k),mul_div_cancel₀ _ hk.ne']
  unfold zbD F
  rw [sum_three hij hik hjk, sum_three hij hik hjk, zbG_self, zbG_ne r d hij, zbG_ne r d hik,
    fin_three hij hik hjk, fin_three hik hij hjk.symm]
  linear_combination -(r i^2)*H

namespace Shape
variable (S : Shape)

def loss (l : Vec) (i : Fin 3) : ℝ := (S.s i^2-l i^2)/(S.e*S.t i)
def short (l : Vec) (i : Fin 3) : ℝ := (S.s i - l i)/S.e

theorem loss_nonneg {l : Vec} (i : Fin 3) (h0 : 0 ≤ l i) (h1 : l i ≤ S.s i) :
    0 ≤ S.loss l i :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h0 h1 2)) (mul_pos S.pos (S.tp i)).le

theorem loss_lower {l : Vec} (i : Fin 3) (h0 : 0 ≤ l i) (h1 : l i ≤ S.s i) :
    min 1 (S.short l i) ≤ S.loss l i := by
  have ht := mul_pos S.pos (S.tp i)
  by_cases hc : S.s i-l i ≤ S.e
  · refine (min_le_right _ _).trans ?_
    rw [loss,short, le_div_iff₀ ht, ← mul_assoc, div_mul_cancel₀ _ S.pos.ne']
    unfold t
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc)]
  · refine (min_le_left _ _).trans ?_
    rw [loss,le_div_iff₀ ht]
    unfold t
    linarith only [pow_le_pow_left₀ h0 (show l i ≤ S.s i-S.e by linarith) 2]

theorem loss_sum {z ζ : ℝ} {d l : Vec} {k : Fin 3}
    (hc : Contact z ζ d k l) (hd : ∀ i, d i ≤ S.s i)
    {i j : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    1 ≤ S.loss l i + S.loss l j + S.loss l k := by
  have hn (a : Fin 3) := S.loss_nonneg a (hc.nonneg a) ((hc.upper a).trans (hd a))
  have hl (a : Fin 3) := S.loss_lower a (hc.nonneg a) ((hc.upper a).trans (hd a))
  have hs : 1 ≤ S.short l i + S.short l j + S.short l k := by
    rw [← sum_three hij hik hjk, Fin.sum_univ_three]
    unfold short
    rw [← add_div,← add_div,le_div_iff₀ S.pos]
    linarith only [hc.perimeter,S.excess]
  by_cases hi : 1 ≤ S.loss l i
  · linarith [hn j,hn k]
  by_cases hj : 1 ≤ S.loss l j
  · linarith [hn i,hn k]
  by_cases hk : 1 ≤ S.loss l k
  · linarith [hn i,hn j]
  linarith only [hs,(min_le_iff.mp (hl i)).resolve_left hi,
    (min_le_iff.mp (hl j)).resolve_left hj,(min_le_iff.mp (hl k)).resolve_left hk]

end Shape

namespace Shape
variable (S : Shape)

theorem loss_scale {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m l : Vec) :
    S.G*(S.c m k*S.loss l j) = S.t i*m k*(S.s j^2-l j^2) := by
  have HG : S.G = S.e*(S.t i*S.t j*S.t k) := by
    rw [← prod_three hij hik hjk]; unfold G; ring
  have h1 : (S.e*S.t j)*S.loss l j = S.s j^2-l j^2 :=
    mul_div_cancel₀ _ (mul_pos S.pos (S.tp j)).ne'
  rw [HG]
  calc
    _ = S.t i*(S.c m k*S.t k)*((S.e*S.t j)*S.loss l j) := by ring
    _ = _ := by rw [h1,S.cm]

def Charge (m g E : Vec) : Prop :=
  ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
    S.t i*(m j*S.s k^2 + m k*S.s j^2 - g i) = S.G*E i

def Deficit (m d E : Vec) (z ζ : ℝ) : Prop :=
  ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ l, Contact z ζ d k l ∧
      A*(S.c m k*S.loss l j + S.c m j*S.loss l k - E i) +
      B*(S.c m k*S.loss l i + S.c m i*S.loss l k - E j) < 0

theorem deficit {m r d E g : Vec} {z ζ : ℝ}
    (hm : m ∈ simplex3) (hp : ∀ i, 0 < m i)
    (hch : Chords m r d z ζ) (hE : S.Charge m g E)
    (hg : ∀ i, g i < r i^2 + ∑ j, m j*r j^2) : S.Deficit m d E z ζ := by
  intro i j k hij hik hjk A B hA hB
  let W := A*S.t i*(g i - m j*d k^2) + B*S.t j*(g j - m i*d k^2)
  by_contra! h
  have hdual (l : Vec) (hc : Contact z ζ d k l) :
      A*S.t i*l j^2 + B*S.t j*l i^2 ≤ W / m k := by
    apply (le_div_iff₀ (hp k)).mpr
    have he := mul_nonneg S.gp.le (h l hc)
    rw [mul_add,mul_left_comm S.G A,mul_left_comm S.G B,
      mul_sub (S.G),mul_sub (S.G),mul_add (S.G),mul_add (S.G),
      S.loss_scale hij hik hjk,S.loss_scale hik hij hjk.symm,
      S.loss_scale hij.symm hjk hik,S.loss_scale hjk hij.symm hik.symm,
      ← hE hij hik hjk,← hE hij.symm hjk hik, hc.fixed] at he
    unfold W; linarith only [he]
  have H' := hch hij hik hjk _ _ _ (mul_pos hA (S.tp i)) (mul_pos hB (S.tp j)) hdual
  have HI := (le_div_iff₀ (hp k)).mp H'
  have hi := (hg i).trans_eq (gram_row hij hik hjk m r d hm (hp k))
  have hj := (hg j).trans_eq (gram_row hij.symm hjk hik m r d hm (hp k))
  unfold W at HI
  linarith only [HI,mul_lt_mul_of_pos_left hi (mul_pos hA (S.tp i)),
    mul_lt_mul_of_pos_left hj (mul_pos hB (S.tp j))]

theorem Deficit.pair {S : Shape} {m d E : Vec} {z ζ : ℝ}
    (h : S.Deficit m d E z ζ) (hin : Inside (S.c m)) (hd0 : ∀ i, d i ≤ S.s i)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (htri : S.c m k ≤ S.c m i + S.c m j) : S.c m k < E i + E j := by
  obtain ⟨l,hc,he⟩ := h hij hik hjk 1 1 one_pos one_pos
  have hX := S.loss_sum hc hd0 hij hik hjk
  have hn := S.loss_nonneg k (hc.nonneg k) ((hc.upper k).trans (hd0 k))
  linarith only [he, mul_le_mul_of_nonneg_right htri hn,
    mul_le_mul_of_nonneg_left hX (hin.pos k).le]
end Shape

namespace Profile
variable (P : Profile)

def fees (a : Vec) (R N : ℝ) : Vec :=
  ![a 2-R+N, (1+P.D)*R+P.c*N, a 0-R-N]

theorem charge (S : Shape) (M : Mat) (m : Vec) :
    S.Charge m (P.grad S M m) (P.fees (S.c m) (P.R S M m) (P.N S M m)) := by
  let R := P.R S M m
  let N := P.N S M m
  have h0 : S.t 0*(m 2*S.s 1^2-m 2*(S.s 1-S.e)^2) = S.G*S.c m 2 := by
    have ht : S.G*S.c m 2 = S.e*S.t 0*S.t 1*(S.c m 2*S.t 2) := by unfold Shape.G; ring
    rw [ht,S.cm]
    unfold Shape.t; ring
  have h2 : S.t 2*(m 0*S.s 1^2-m 0*(S.s 1-S.e)^2) = S.G*S.c m 0 := by
    have ht : S.G*S.c m 0 = S.e*S.t 2*S.t 1*(S.c m 0*S.t 0) := by unfold Shape.G; ring
    rw [ht,S.cm]
    unfold Shape.t; ring
  have e0 : S.t 0*((R-N)/S.t 0) = R-N := mul_div_cancel₀ _ (S.tp 0).ne'
  have e1 : S.t 1*(((1+P.D)*R+P.c*N)/S.t 1) = (1+P.D)*R+P.c*N :=
    mul_div_cancel₀ _ (S.tp 1).ne'
  have e2 : S.t 2*((R+N)/S.t 2) = R+N := mul_div_cancel₀ _ (S.tp 2).ne'
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | skip
  all_goals
    simp only [Fin.mk_zero,Fin.mk_one,Fin.reduceFinMk,grad,fees,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    unfold R N at e0 e1 e2
    linarith only [h0,h2,congrArg (S.G * ·) e0,congrArg (S.G * ·) e1,congrArg (S.G * ·) e2]

theorem fees_pos (hv : P.Valid) {S : Shape} {m d : Vec} {z ζ r n : ℝ}
    (h : S.Deficit m d (P.fees (S.c m) r n) z ζ)
    (hin : Inside (S.c m)) (hd : ∀ i, d i ≤ S.s i) :
    0 < r ∧ r < S.b m ∧ -P.D*r < (1+P.c)*n ∧ (1-P.c)*n < P.D*r := by
  have a : (0:Fin 3) ≠ 1 := by decide
  have b : (0:Fin 3) ≠ 2 := by decide
  have c : (1:Fin 3) ≠ 2 := by decide
  have h2 := h.pair hin hd a b c (by linarith only [hin.right])
  have h1 := h.pair hin hd b a c.symm (by linarith only [hin.mid])
  have h0 := h.pair hin hd c a.symm b.symm (by linarith only [hin.left])
  simp only [fees,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  refine ⟨?_,?_,?_,?_⟩
  · apply (mul_pos_iff_of_pos_left hv.dp).mp
    linarith only [mul_lt_mul_of_pos_left h0 hv.low,mul_lt_mul_of_pos_left h2 hv.high]
  · unfold Shape.b; linarith only [h1]
  · linarith only [h2]
  · linarith only [h0]
end Profile

end MinPlus38
end
