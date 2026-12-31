import Submission.MinPlusLocal.Sine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- Common constants for an angular region. -/
structure Angle where
  big : ℝ
  eps : ℝ
  small : ℝ
  dlo : ℝ
  dhi : ℝ
  elo : ℝ
  ehi : ℝ
  neg : ℝ
  pos : ℝ
  σ : ℝ
  I : ℝ
  H : ℝ
  K : ℝ
  b : ℝ

namespace Angle
variable (A : Angle)

def L := A.big - 2.4*A.eps
def G := 2*A.big - 3.4*A.eps
def Q := A.I*(1 + A.σ^2/6)

structure Fits (S : Shape) : Prop where
  eps : S.e ≤ A.eps
  small : S.s 1 ≤ A.small
  big0 : A.big ≤ S.s 0
  big2 : A.big ≤ S.s 2
  t0 : A.dlo*S.t 0 ≤ S.e ∧ S.e ≤ A.dhi*S.t 0
  t2 : A.dlo*S.t 2 ≤ S.e ∧ S.e ≤ A.dhi*S.t 2
  t1 : A.elo*S.t 1 ≤ S.e ∧ S.e ≤ A.ehi*S.t 1
  skew : A.neg*S.e ≤ S.s 0-S.s 2 ∧ S.s 0-S.s 2 ≤ A.pos*S.e

structure Valid : Prop where
  small : 0 < A.small
  eps : 0 < A.eps
  dl : 0 < A.dlo
  dh : A.dlo ≤ A.dhi
  dh1 : A.dhi ≤ 0.1
  el : 0 < A.elo
  eh : A.elo ≤ A.ehi
  eh1 : A.ehi ≤ 1/3
  neg : -1 ≤ A.neg
  pos : A.pos ≤ 1
  ip : 0 < A.I
  hp : 1 ≤ A.H
  sp : 0 < A.σ
  kp : 0 < A.K
  bp : 0 ≤ A.b
  length : A.small < 2*A.L
  sum : A.small < A.G
  ij : A.I^2*A.G^2 ≤ A.G^2-A.small^2
  ub : 4*A.L^2 ≤ A.H^2*(4*A.L^2-A.small^2)
  slim : A.K ≤ 0.23
  gain : A.K*3.1416 ≤ 2*A.σ*A.Q
  cost : 0.0947*(1+A.elo) ≤ 2*A.elo*A.Q*A.b
end Angle

namespace Angle
variable (A : Angle)

theorem valid_I (ha : A.Valid) (S : Shape) (hf : A.Fits S) :
    A.I ≤ √(1 - S.s 1^2/A.G^2) := by
  have hg := ha.small.trans ha.sum
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < A.G^2)]
  linarith only [ha.ij,pow_le_pow_left₀ (S.info 1).1.le hf.small 2]

theorem valid_H (ha : A.Valid) (S : Shape) (hf : A.Fits S) :
    1 ≤ A.H*√(1 - S.s 1^2/(4*A.L^2)) := by
  have hL : 0 < A.L := by linarith only [ha.length,ha.small]
  have hH : 0 < A.H := zero_lt_one.trans_le ha.hp
  have hB : 0 < 4*A.L^2 := by positivity
  have h : 1/(A.H^2) ≤ 1 - S.s 1^2/(4*A.L^2) := by
    apply (div_le_iff₀ (by positivity : 0 < A.H^2)).mpr
    rw [sub_mul,div_mul_eq_mul_div,le_sub_comm, div_le_iff₀ hB]
    linarith only [ha.ub,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (S.info 1).1.le hf.small 2) (sq_nonneg A.H)]
  apply (div_le_iff₀' hH).mp
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,one_pow]; exact h

theorem valid_cost (ha : A.Valid) (S : Shape) (hf : A.Fits S) :
    0.0947*S.s 1 ≤ A.Q*A.b*S.e := by
  have hE : A.elo * (2*S.s 1-S.e) ≤ S.e := hf.t1.1
  apply (mul_le_mul_iff_right₀ (show 0 < 2*A.elo by have := ha.el; positivity)).mp
  linarith only [hE, mul_le_mul_of_nonneg_right ha.cost S.pos.le]

theorem valid_gain (ha : A.Valid) (S : Shape) (z : ℝ) (hz : A.σ*S.s 1 ≤ z) :
    A.K ≤ 2 * (z/Real.pi) * (A.Q/S.s 1) := by
  have hS := (S.info 1).1
  have hQ : 0 < A.Q := by have := ha.ip; unfold Q; positivity
  have hh : A.K*Real.pi ≤ A.K*3.1416 := mul_le_mul_of_nonneg_left
    (by linarith only [Real.pi_lt_d20]) ha.kp.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (hh.trans ha.gain) hS.le,
    mul_le_mul_of_nonneg_right hz hQ.le]
end Angle

namespace Angle
variable (A : Angle)
structure Estimate (e x p : ℝ) : Prop where
  sign : (0 ≤ x → 0 ≤ p) ∧ (x ≤ 0 → p ≤ 0)
  upper : |p| ≤ A.H * |x|
  lower : A.K * |x| ≤ |p|
  extra : A.K * (1.23*|x|-A.b*e) ≤ |p|
end Angle

namespace Angle
variable (A : Angle)

theorem estimate (ha : A.Valid) (S : Shape) (hf : A.Fits S)
    {z ζ : ℝ} {d l : Vec} {k : Fin 3}
    (hc : Contact z ζ d k l) (hz : A.σ*S.s 1 ≤ z)
    (h1 : l 1 ≤ S.s 1) (h0 : A.L ≤ l 0) (h2 : A.L ≤ l 2) (hg : A.G ≤ l 0+l 2) :
    A.Estimate S.e (l 0-l 2) (srPhi (l 0) (l 1) (l 2) z) := by
  let X := |l 0-l 2|
  let u := X / l 1
  let I := √(1 - S.s 1^2/A.G^2)
  let I' := √(1 - S.s 1^2/(4*A.L^2))
  have hS := (S.info 1).1
  have hZ := (mul_pos ha.sp hS).trans_le hz
  have hl := hZ.trans_le hc.axis
  have hm : S.s 1 < 2*A.L := hf.small.trans_lt ha.length
  have hs : S.s 1 < A.G := hf.small.trans_lt ha.sum
  have hl0 : S.s 1 ≤ 2*l 0 := by linarith only [hm,h0]
  have hl2 : S.s 1 ≤ 2*l 2 := by linarith only [hm,h2]
  have hF : A.σ^2*S.s 1^2 ≤ z^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_pos ha.sp hS).le hz 2
  obtain ⟨hs0,hs2,_,hu,hi⟩ := sr2Ang_bounds _ _ _ _ _ _ _ hZ hc.axis h1 h0 h2 hm
    (sq_nonneg _) hF hc.tri I' u rfl rfl
  have hcub := sr2Ang_lowerS _ _ _ _ _ _ _ hZ hc.axis h1 hl0 hl2 hs hg (sq_nonneg _)
    hF hc.tri I u rfl rfl
  have htan := tanAng_lowerS _ _ _ _ _ _ _ hZ hc.axis h1 hl0 hl2 hs hg (sq_nonneg _)
    hF hc.tri I u rfl rfl
  have hI : A.I ≤ I := A.valid_I ha S hf
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hl.le
  have hX : 0 ≤ X := abs_nonneg _
  have hh : A.Q/S.s 1*X ≤ I*u*(1+A.σ^2/6) := by
    have he : X / S.s 1 ≤ u := div_le_div_of_nonneg_left hX hl h1
    calc
      _ = (A.I * (X/S.s 1)) * (1+A.σ^2/6) := by unfold Q; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hI he (by positivity) (ha.ip.le.trans hI))
        (by positivity)
  have hK := A.valid_gain ha S z hz
  have hp : 0 < 2 * (z / Real.pi) := by positivity
  refine ⟨⟨hs0,hs2⟩,hu.trans ?_,?_,?_⟩
  · apply (div_le_iff₀ hi).mpr
    have he : z*u ≤ X := by
      unfold u
      rw [← mul_div_assoc,div_le_iff₀ hl]
      exact (mul_le_mul_of_nonneg_right hc.axis hX).trans_eq (mul_comm _ _)
    have hH : 1 ≤ A.H*I' := A.valid_H ha S hf
    change z*u ≤ A.H*X*I'
    linarith only [he,mul_le_mul_of_nonneg_right hH hX]
  · apply le_trans _ hcub
    have hc0 : 0 ≤ I ^ 2/6*u^3 := by positivity
    have ht := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc0 (a := u))
      (show 0 ≤ z * (2*I/Real.pi) * (1+A.σ^2/6) by unfold I; positivity)
    apply le_trans _ ht
    change A.K*X ≤ _
    apply le_trans (mul_le_mul_of_nonneg_right hK hX)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (by ring)
  · change A.K*(1.23*X-A.b*S.e) ≤ _
    by_cases hn : 1.23*X-A.b*S.e ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha.kp.le hn) (abs_nonneg _)
    apply le_trans _ htan
    apply le_trans (mul_le_mul_of_nonneg_right hK (le_of_not_ge hn))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hb : 0.0947 ≤ A.Q/S.s 1*(A.b*S.e) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hS]
      linarith only [A.valid_cost ha S hf]
    linarith only [hh,hb]

theorem Estimate.reverse {A : Angle} {e x p : ℝ} (h : A.Estimate e x p) :
    A.Estimate e (-x) (-p) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact fun hx => neg_nonneg.mpr (h.sign.2 (neg_nonneg.mp hx))
  · exact fun hx => neg_nonpos.mpr (h.sign.1 (neg_nonpos.mp hx))
  · simpa only [abs_neg] using h.upper
  · simpa only [abs_neg] using h.lower
  · simpa only [abs_neg] using h.extra
end Angle

end MinPlus38
end
