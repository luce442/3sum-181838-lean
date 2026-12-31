import Submission.MinPlusLocal.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- A symmetric matrix representing the penalty on two mass coordinates. -/
structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Mat
variable (M : Mat)

def val (x y : ℝ) : ℝ := M.a*x^2 + 2*M.b*x*y + M.c*y^2
def fst (x y : ℝ) : ℝ := M.a*x + M.b*y
def snd (x y : ℝ) : ℝ := M.b*x + M.c*y
def plus (N : Mat) : Mat := ⟨M.a+N.a,M.b+N.b,M.c+N.c⟩

def rankOne (a b k : ℝ) : Mat := ⟨k*a^2,k*a*b,k*b^2⟩

theorem plus_val (N : Mat) (x y : ℝ) : (M.plus N).val x y = M.val x y + N.val x y := by
  unfold val plus; dsimp; ring

theorem rankOne_val (a b k x y : ℝ) : (rankOne a b k).val x y = k*(a*x+b*y)^2 := by
  unfold val rankOne; dsimp; ring

theorem polar (x y u v t : ℝ) :
    M.val (x+t*u) (y+t*v) =
      M.val x y + 2*t*(M.fst x y*u+M.snd x y*v) + t^2*M.val u v := by
  unfold val fst snd; ring

def Dominates (u : ℝ) : Prop :=
  1 < M.a ∧ (M.b-u)^2 ≤ (M.a-1)*(M.c-u^2)

theorem dominates_sq {u : ℝ} (hm : M.Dominates u) (x y : ℝ) :
    (x+u*y)^2 ≤ M.val x y := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hm.1)).mp
  unfold val
  linarith only [sq_nonneg ((M.a-1)*x+(M.b-u)*y),
    mul_le_mul_of_nonneg_right hm.2 (sq_nonneg y)]
end Mat

/-- Quadratic core plus optionally one squared hinge on each side. -/
structure Profile where
  D : ℝ
  c : ℝ
  core : Mat
  l : ℝ
  r : ℝ
  kl : ℝ
  kr : ℝ

namespace Profile
variable (P : Profile)

def X (a : Vec) : ℝ := (a 0 + a 2 - (1+P.D)*a 1)/2
def Y (a : Vec) : ℝ := (a 2 - a 0 - P.c*a 1)/2

def left (x y : ℝ) : ℝ := -P.core.snd x y - P.l*P.core.fst x y
def right (x y : ℝ) : ℝ := P.core.snd x y - P.r*P.core.fst x y

def penalty (x y : ℝ) : ℝ :=
  P.core.val x y + P.kl*(max 0 (P.left x y))^2 + P.kr*(max 0 (P.right x y))^2

def U (S : Shape) (m : Vec) : ℝ :=
  S.flat m + S.G * P.penalty (P.X (S.c m)) (P.Y (S.c m))

theorem contU (S : Shape) : Continuous (P.U S) := by
  unfold U Shape.flat Shape.c penalty X Y left right Mat.fst Mat.snd Mat.val
  fun_prop

structure Valid : Prop where
  dp : 0 < P.D
  low : 0 < 1 + P.c
  high : 0 < 1 - P.c
  lp : 0 < P.l
  rp : 0 < P.r
  kl : 0 ≤ P.kl
  kr : 0 ≤ P.kr
  d0 : P.core.Dominates 0
  dl : P.core.Dominates (-P.D/(1+P.c))
  dr : P.core.Dominates (P.D/(1-P.c))

theorem core_le (hv : P.Valid) (x y : ℝ) : P.core.val x y ≤ P.penalty x y := by
  unfold penalty
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hv.kl (sq_nonneg _)))
    (le_add_of_nonneg_right (mul_nonneg hv.kr (sq_nonneg _)))

end Profile

/-- Strict triangle inequalities for the rescaled masses at any point where
the corrected barrier could improve on the old one. -/
structure Inside (a : Vec) : Prop where
  left : 0 < a 1 + a 2 - a 0
  mid : 0 < a 0 + a 2 - a 1
  right : 0 < a 1 + a 0 - a 2

theorem Inside.pos {a : Vec} (h : Inside a) (i : Fin 3) : 0 < a i := by
  fin_cases i
  · change 0 < a 0; linarith only [h.mid,h.right]
  · change 0 < a 1; linarith only [h.left,h.right]
  · change 0 < a 2; linarith only [h.left,h.mid]

theorem Profile.interior (P : Profile) (hv : P.Valid) (S : Shape) (m : Vec)
    (hm : m ∈ simplex3) (h : P.U S m < S.V m) : Inside (S.c m) := by
  let a := S.c m
  let b := S.b m
  let x := P.X a
  let y := P.Y a
  have hf : P.core.val x y < b^2 :=
    (P.core_le hv _ _).trans_lt ((mul_lt_mul_iff_right₀ S.gp).mp (lt_of_add_lt_add_left h))
  have hall (u : ℝ) (hu : P.core.Dominates u) : (x+u*y)^2 < b^2 :=
    lt_of_le_of_lt (P.core.dominates_sq hu _ _) hf
  have hx : x = b - P.D*a 1/2 := by unfold x Profile.X b Shape.b a; ring
  have ha1 : 0 ≤ a 1 := div_nonneg (hm.1 1) (S.tp 1).le
  have hb : 0 < b := by
    by_contra! hn
    have hx' : x ≤ b := by linarith only [hx,mul_nonneg hv.dp.le ha1]
    have h0 := hall 0 hv.d0
    rw [zero_mul,add_zero] at h0
    exact (not_le_of_gt h0) (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ -x-b by linarith)])
  have test (u : ℝ) (hu : P.core.Dominates u) : x + u*y < b := by
    exact lt_of_not_ge fun hn =>
      (not_le_of_gt (hall u hu)) (pow_le_pow_left₀ hb.le hn 2)
  change Inside a
  constructor
  · have hl := (mul_lt_mul_iff_right₀ hv.low).mpr (test _ hv.dl)
    rw [mul_add, ← mul_assoc _ (-P.D / _), mul_div_cancel₀ _ hv.low.ne'] at hl
    unfold y Profile.Y at hl
    apply (mul_pos_iff_of_pos_left hv.dp).mp
    linear_combination 2 * hl - 2*(1+P.c)*hx
  · exact (div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp hb
  · have hr := (mul_lt_mul_iff_right₀ hv.high).mpr (test _ hv.dr)
    rw [mul_add, ← mul_assoc _ (P.D / _), mul_div_cancel₀ _ hv.high.ne'] at hr
    unfold y Profile.Y at hr
    apply (mul_pos_iff_of_pos_left hv.dp).mp
    linear_combination 2 * hr - 2*(1-P.c)*hx

namespace Profile
variable (P : Profile)

def ml : Mat := Mat.rankOne (-P.core.b-P.l*P.core.a) (-P.core.c-P.l*P.core.b) P.kl
def mr : Mat := Mat.rankOne (P.core.b-P.r*P.core.a) (P.core.c-P.r*P.core.b) P.kr

def matrix (i j : Bool) : Mat :=
  let M := if i then P.core.plus P.ml else P.core
  if j then M.plus P.mr else M

def active (x y : ℝ) : Bool × Bool :=
  (decide (0 ≤ P.left x y), decide (0 ≤ P.right x y))

theorem ml_val (x y : ℝ) : P.ml.val x y = P.kl * (P.left x y)^2 := by
  rw [ml,Mat.rankOne_val]; unfold left Mat.snd Mat.fst; ring

theorem mr_val (x y : ℝ) : P.mr.val x y = P.kr * (P.right x y)^2 := by
  rw [mr,Mat.rankOne_val]; unfold right Mat.snd Mat.fst; ring

theorem matrix_val (i j : Bool) (x y : ℝ) :
    (P.matrix i j).val x y = P.core.val x y +
      (if i then P.kl*(P.left x y)^2 else 0) +
      (if j then P.kr*(P.right x y)^2 else 0) := by
  cases i <;> cases j <;> simp [matrix, Mat.plus_val,ml_val,mr_val]

theorem active_val (x y : ℝ) :
    (P.matrix (P.active x y).1 (P.active x y).2).val x y = P.penalty x y := by
  rw [matrix_val]
  simp only [active, penalty, decide_eq_true_eq]
  by_cases hl : 0 ≤ P.left x y <;> by_cases hr : 0 ≤ P.right x y <;>
    simp [hl,hr,max_def]
end Profile

theorem hinge_upper {f : ℝ → ℝ} (hf : Continuous f) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), k*(max 0 (f t))^2 ≤ (if 0 ≤ f 0 then k*(f t)^2 else 0) := by
  by_cases h : 0 ≤ f 0
  · filter_upwards with t
    rw [if_pos h]
    by_cases ht : 0 ≤ f t
    · rw [max_eq_right ht]
    · rw [max_eq_left (le_of_not_ge ht),zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_nonneg hk (sq_nonneg _)
  · filter_upwards [hf.continuousAt.eventually (eventually_lt_nhds (lt_of_not_ge h))] with t ht
    rw [if_neg h,max_eq_left (le_of_lt ht)]
    simp

namespace Profile
variable (P : Profile)

def quad (S : Shape) (M : Mat) (m : Vec) : ℝ :=
  S.flat m + S.G*M.val (P.X (S.c m)) (P.Y (S.c m))

def branch (S : Shape) (m : Vec) : Bool × Bool := P.active (P.X (S.c m)) (P.Y (S.c m))

theorem select_eq (S : Shape) (m : Vec) :
    P.quad S (P.matrix (P.branch S m).1 (P.branch S m).2) m = P.U S m := by
  rw [quad,branch,active_val]; rfl

theorem select_upper (hv : P.Valid) (S : Shape) (m v : Vec) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P.U S (move m v t) ≤
      P.quad S (P.matrix (P.branch S m).1 (P.branch S m).2) (move m v t) := by
  let x := fun t => P.X (S.c (move m v t))
  let y := fun t => P.Y (S.c (move m v t))
  have hx : Continuous x := by unfold x X Shape.c move; fun_prop
  have hy : Continuous y := by unfold y Y Shape.c move; fun_prop
  have h0 : move m v 0 = m := by ext; simp [move]
  have hl := hinge_upper (f := fun t => P.left (x t) (y t)) (by
    unfold left Mat.fst Mat.snd; fun_prop) hv.kl
  have hr := hinge_upper (f := fun t => P.right (x t) (y t)) (by
    unfold right Mat.fst Mat.snd; fun_prop) hv.kr
  filter_upwards [hl,hr] with t ht hu
  unfold U quad
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ S.gp.le
  rw [matrix_val]
  simp only [branch,active,decide_eq_true_eq,penalty]
  simp only [x,y,h0] at ht hu
  exact add_le_add (add_le_add le_rfl ht) hu

def R (S : Shape) (M : Mat) (m : Vec) := M.fst (P.X (S.c m)) (P.Y (S.c m))
def N (S : Shape) (M : Mat) (m : Vec) := M.snd (P.X (S.c m)) (P.Y (S.c m))

def grad (S : Shape) (M : Mat) (m : Vec) : Vec :=
  let r := P.R S M m
  let n := P.N S M m
  ![m 1*S.s 2^2 + m 2*(S.s 1-S.e)^2 + S.G*((r-n)/S.t 0),
    m 0*S.s 2^2 + m 2*S.s 0^2 - S.G*(((1+P.D)*r+P.c*n)/S.t 1),
    m 1*S.s 0^2 + m 0*(S.s 1-S.e)^2 + S.G*((r+n)/S.t 2)]

theorem X_move (S : Shape) (m v : Vec) (t : ℝ) :
    P.X (S.c (move m v t)) = P.X (S.c m) + t*P.X (S.c v) := by
  unfold X Shape.c move; ring

theorem Y_move (S : Shape) (m v : Vec) (t : ℝ) :
    P.Y (S.c (move m v t)) = P.Y (S.c m) + t*P.Y (S.c v) := by
  unfold Y Shape.c move; ring

theorem grad_eval (S : Shape) (M : Mat) (m v : Vec) :
    wt v (P.grad S M m) =
      v 0*(m 1*S.s 2^2+m 2*(S.s 1-S.e)^2) + v 1*(m 0*S.s 2^2+m 2*S.s 0^2) +
      v 2*(m 1*S.s 0^2+m 0*(S.s 1-S.e)^2) +
      2*S.G*(P.R S M m*P.X (S.c v)+P.N S M m*P.Y (S.c v)) := by
  simp only [wt,grad,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,X,Y,Shape.c]
  ring

theorem quad_move (S : Shape) (M : Mat) (m v : Vec) (t : ℝ) :
    P.quad S M (move m v t) =
    P.quad S M m + t * wt v (P.grad S M m) + t^2 * P.quad S M v := by
  rw [quad, X_move,Y_move,M.polar,grad_eval]
  unfold quad Shape.flat move R N
  ring

theorem euler (S : Shape) (M : Mat) (m : Vec) :
    wt m (P.grad S M m) = 2*P.quad S M m := by
  rw [grad_eval]
  unfold quad R N Mat.fst Mat.snd Mat.val Shape.flat
  ring
end Profile

namespace Profile
variable (P : Profile)

/-- The signs determining the active pieces can also be read in the
dual variable, once the first dual coordinate is positive. -/
def Window (i j : Bool) (v : ℝ) : Prop :=
  -P.D ≤ (1+P.c)*v ∧ (1-P.c)*v ≤ P.D ∧
  (if i then v ≤ -P.l else -P.l ≤ v) ∧
  (if j then P.r ≤ v else v ≤ P.r)

def Aligned : Prop := 0 ≤ P.core.b+P.l*P.core.a ∧ 0 ≤ P.r*P.core.a-P.core.b

theorem active_sign (hv : P.Valid) (hd : P.Aligned) (x y : ℝ)
    (i j : Bool) (ha : (i,j) = P.active x y)
    (hR : 0 < (P.matrix i j).fst x y) :
    let v := (P.matrix i j).snd x y / (P.matrix i j).fst x y
    (if i then v ≤ -P.l else -P.l ≤ v) ∧
    (if j then P.r ≤ v else v ≤ P.r) := by
  intro v
  let U := P.core
  have hl : if i then 0 ≤ P.left x y else P.left x y ≤ 0 := by
    have hi := congrArg Prod.fst ha
    simp only [active] at hi
    rw [hi]; simp only [decide_eq_true_eq]; split <;> linarith
  have hr : if j then 0 ≤ P.right x y else P.right x y ≤ 0 := by
    have hj := congrArg Prod.snd ha
    simp only [active] at hj
    rw [hj]; simp only [decide_eq_true_eq]; split <;> linarith
  have hnn (t : ℝ) : 0 ≤ U.a*t^2+2*U.b*t+U.c := by
    have he := P.core.dominates_sq hv.d0 t 1
    unfold Mat.val at he
    unfold U; linarith only [he, sq_nonneg t]
  have el : (P.core.plus P.ml).fst x y =
      U.fst x y - P.kl*(U.b+P.l*U.a)*P.left x y := by
    unfold U ml left Mat.rankOne Mat.plus Mat.fst Mat.snd; dsimp; ring
  have er (M : Mat) : (M.plus P.mr).fst x y =
      M.fst x y - P.kr*(P.r*U.a-U.b)*P.right x y := by
    unfold U mr right Mat.rankOne Mat.plus Mat.fst Mat.snd; dsimp; ring
  have el' : -(P.core.plus P.ml).snd x y - P.l*(P.core.plus P.ml).fst x y =
      (1+P.kl*(U.a*P.l^2+2*U.b*P.l+U.c))*P.left x y := by
    unfold U ml left Mat.rankOne Mat.plus Mat.snd Mat.fst; dsimp; ring
  have er' : (P.core.plus P.mr).snd x y - P.r*(P.core.plus P.mr).fst x y =
      (1+P.kr*(U.a*(-P.r)^2+2*U.b*(-P.r)+U.c))*P.right x y := by
    unfold U mr right Mat.rankOne Mat.plus Mat.snd Mat.fst; dsimp; ring
  have hh : -P.l ≤ P.r := by linarith only [hv.lp,hv.rp]
  cases i <;> cases j <;> simp only [Bool.false_eq_true, if_true, if_false] at hl hr ⊢
  · unfold v
    rw [le_div_iff₀ hR, div_le_iff₀ hR]
    change -P.l * U.fst x y ≤ U.snd x y ∧ U.snd x y ≤ P.r * U.fst x y
    unfold left at hl
    unfold right at hr
    unfold U
    constructor <;> linarith
  · have h1 : P.r ≤ v := by
      apply (le_div_iff₀ hR).mpr
      change P.r*(P.core.plus P.mr).fst x y ≤ (P.core.plus P.mr).snd x y
      have he := mul_nonneg (add_nonneg zero_le_one (mul_nonneg hv.kr (hnn (-P.r)))) hr
      linarith only [he,er']
    exact ⟨hh.trans h1,h1⟩
  · have h1 : v ≤ -P.l := by
      apply (div_le_iff₀ hR).mpr
      change (P.core.plus P.ml).snd x y ≤ -P.l*(P.core.plus P.ml).fst x y
      have he := mul_nonneg (add_nonneg zero_le_one (mul_nonneg hv.kl (hnn P.l))) hl
      linarith only [he,el']
    exact ⟨h1,h1.trans hh⟩
  · change 0 < ((P.core.plus P.ml).plus P.mr).fst x y at hR
    rw [er,el] at hR
    have h1 : 0 < U.fst x y := by
      unfold U at *
      linarith only [hR, mul_nonneg (mul_nonneg hv.kl hd.1) hl, mul_nonneg (mul_nonneg hv.kr hd.2) hr]
    unfold left at hl
    unfold right at hr
    unfold U at h1
    exfalso
    linarith only [hl,hr,mul_pos (add_pos hv.lp hv.rp) h1]
end Profile

end MinPlus38
end
