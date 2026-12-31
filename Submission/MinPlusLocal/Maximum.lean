import Submission.MinPlusLocal.Deficit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

def Mat.det (M : Mat) : ℝ := M.a*M.c-M.b^2

/-- Coefficients of the two contact inequalities. Scaling all five entries
by the same positive number leaves the separation problem unchanged. -/
structure Row where
  a : ℝ
  b : ℝ
  h : ℝ
  L : ℝ
  J : ℝ

def Row.test (W : Row) (A B x y u : ℝ) : ℝ :=
  A*(W.a*x + W.b*u-W.L) + B*(W.a*y+W.h*u-W.J)

namespace Profile
variable (P : Profile)

def corner (M : Mat) (s v : ℝ) : Row :=
  let E := P.D*M.det
  let W := M.det-M.c+M.b*v
  let Z := P.c*W+P.D*(M.a*v-M.b)
  ⟨E+W+s*Z, E+W-s*Z, 2*W, E*(1+P.D+P.c*v), W+s*Z+E*s*v⟩

def ray (s : ℝ) : Row :=
  ⟨1+P.D+s*P.c,1+P.D-s*P.c,2,0,1+P.D+s*P.c⟩

def Separates (S : Shape) (M : Mat) (s v z ζ : ℝ) (d : Vec) (j k : Fin 3) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ l, Contact z ζ d k l →
    0 ≤ (P.corner M s v).test A B (S.loss l j) (S.loss l 1) (S.loss l k) ∧
    0 ≤ (P.ray s).test A B (S.loss l j) (S.loss l 1) (S.loss l k)

def Eliminates (S : Shape) (M : Mat) (v z ζ : ℝ) (d : Vec) : Prop :=
  P.Separates S M 1 v z ζ d 0 2 ∨ P.Separates S M (-1) v z ζ d 2 0

theorem coefficients (S : Shape) (M : Mat) (m : Vec) (r n v : ℝ)
    (hr : r = P.R S M m) (hn : n = P.N S M m) (he : r*v = n) :
    let a := S.c m
    let W := r*(M.det-M.c+M.b*v)+M.det*(S.b m-r)
    let Z := P.c*W+P.D*(M.a*n-M.b*r)
    2*W = P.D*M.det*a 1 ∧ 2*Z = P.D*M.det*(a 2-a 0) := by
  intro a W Z
  have hc : M.c*r-M.b*n = M.det*P.X a := by
    rw [hr,hn]
    unfold R N Mat.fst Mat.snd Mat.det a; ring
  have hd : M.a*n-M.b*r = M.det*P.Y a := by
    rw [hr,hn]
    unfold R N Mat.fst Mat.snd Mat.det a; ring
  have hX : 2*P.X a = 2*S.b m-P.D*a 1 := by unfold X Shape.b a; ring
  have hY : 2*P.Y a = a 2 - a 0 - P.c*a 1 := by unfold Y; ring
  have hw : 2*W = P.D*M.det*a 1 := by
    unfold W
    linarith only [hc,congrArg (M.det * ·) hX,congrArg (M.b * ·) he]
  exact ⟨hw,by unfold Z; linarith only [congrArg (P.c * ·) hw,congrArg (P.D * ·) hd,congrArg (P.D*M.det * ·) hY]⟩

theorem row_identity (S : Shape) (M : Mat) (m : Vec) (r n v : ℝ)
    (hr : r = P.R S M m) (hn : n = P.N S M m) (he : r*v = n)
    (s : ℝ) (j k : Fin 3) (hj : S.c m j = S.b m + (S.c m 1-s*(S.c m 2-S.c m 0))/2)
    (hk : S.c m k = S.b m + (S.c m 1+s*(S.c m 2-S.c m 0))/2)
    (hf : P.fees (S.c m) r n j = S.c m k-r+s*n)
    (A B x y u : ℝ) :
    P.D*M.det * (A*(S.c m k*x + S.c m j*u - P.fees (S.c m) r n 1) +
      B*(S.c m k*y+S.c m 1*u-P.fees (S.c m) r n j)) =
    r*(P.corner M s v).test A B x y u + M.det*(S.b m-r)*(P.ray s).test A B x y u := by
  obtain ⟨h1,h2⟩ := P.coefficients S M m r n v hr hn he
  let T := M.det*(S.b m-r)
  let C := P.corner M s v
  let R := P.ray s
  have e1 : P.D*M.det*S.c m k = r*C.a + T*R.a := by
    dsimp only [C,corner,T,R,ray]
    rw [hk]
    linarith only [h1,congrArg (s*·) h2,congrArg (P.D*M.a*s*·) he]
  have e2 : P.D*M.det*S.c m j = r*C.b + T*R.b := by
    dsimp only [C,corner,T,R,ray]
    rw [hj]
    linarith only [h1,congrArg (s*·) h2,congrArg (P.D*M.a*s*·) he]
  have e3 : P.D*M.det*S.c m 1 = r*C.h + T*R.h := by
    dsimp only [C,corner,T,R,ray]
    linarith only [h1]
  have e4 : P.D*M.det*P.fees (S.c m) r n 1 = r*C.L + T*R.L := by
    change P.D*M.det*((1+P.D)*r+P.c*n) = _
    dsimp only [C,corner,T,R,ray]
    rw [← he]; ring
  have e5 : P.D*M.det*P.fees (S.c m) r n j = r*C.J + T*R.J := by
    rw [hf, mul_add, mul_sub, e1, ← he]
    dsimp only [C,corner,T,R,ray]; ring
  change _ = r*C.test A B x y u + T*R.test A B x y u
  unfold Row.test
  linear_combination (A*x+B*y)*e1 + A*u*e2 + B*u*e3 - A*e4 - B*e5
end Profile

namespace Profile
variable (P : Profile)

theorem incompatible (S : Shape) (M : Mat) (m : Vec) (r n v : ℝ)
    (hr : r = P.R S M m) (hn : n = P.N S M m) (he : r*v = n)
    (hp : 0 < r) (hb : r < S.b m) (hd : 0 < P.D) (hm : 0 < M.det)
    (z ζ : ℝ) (d : Vec) (hf : S.Deficit m d (P.fees (S.c m) r n) z ζ)
    (hsep : P.Eliminates S M v z ζ d) : False := by
  have aux (s : ℝ) (j k : Fin 3) (h1 : (1 : Fin 3) ≠ j) (h2 : (1 : Fin 3) ≠ k) (h3 : j ≠ k)
      (hj : S.c m j = S.b m + (S.c m 1-s*(S.c m 2-S.c m 0))/2)
      (hk : S.c m k = S.b m + (S.c m 1+s*(S.c m 2-S.c m 0))/2)
      (hfee : P.fees (S.c m) r n j = S.c m k-r+s*n)
      (h : P.Separates S M s v z ζ d j k) : False := by
    obtain ⟨A,B,hA,hB,ht⟩ := h
    obtain ⟨l,hl,hbad⟩ := hf h1 h2 h3 A B hA hB
    have H := mul_neg_of_pos_of_neg (mul_pos hd hm) hbad
    rw [P.row_identity S M m r n v hr hn he s j k hj hk hfee] at H
    exact (not_lt_of_ge (add_nonneg (mul_nonneg hp.le (ht l hl).1)
      (mul_nonneg (mul_pos hm (sub_pos.mpr hb)).le (ht l hl).2))) H
  rcases hsep with H|H
  · refine aux 1 0 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ H
    · unfold Shape.b; ring
    · unfold Shape.b; ring
    · change S.c m 2-r+n = _; ring
  · refine aux (-1) 2 0 (by decide) (by decide) (by decide) ?_ ?_ ?_ H
    · unfold Shape.b; ring
    · unfold Shape.b; ring
    · change S.c m 0-r-n = _; ring

def Curvature (S : Shape) (M : Mat) (σ : ℝ) : Prop :=
  ∀ v : Vec, (∑ i, v i) = 0 → P.quad S M v + (σ*S.s 1*(v 2-v 0)/2)^2 ≤ 0

def Safe (S : Shape) (i j : Bool) : Prop :=
  let M := P.matrix i j
  0 < M.det ∧ ∃ σ : ℝ, 0 < σ ∧ P.Curvature S M σ ∧
    ∀ (v z ζ : ℝ) (d : Vec), P.Window i j v → σ*S.s 1 ≤ z →
      (∀ i, 0 ≤ d i) → (∀ i, d i ≤ S.s i) → P.Eliminates S M v z ζ d

def Ready (S : Shape) : Prop := P.Valid ∧ P.Aligned ∧ ∀ i j, P.Safe S i j

end Profile

def axis (m : Vec) (b : ℝ) : Vec :=
  let v : Vec := ![-b/2,0,b/2]
  fun i => v i - wt m v

theorem axis_eval (m u : Vec) (b : ℝ) :
    wt u (axis m b) = b*(u 2-u 0)/2 - (∑ i, u i)*(b*(m 2-m 0)/2) := by
  simp only [wt,axis,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring

namespace Profile
variable (P : Profile)

theorem support_at {X : Type} [MetricSpace X] (u : Fin 3 → X) (S : Shape)
    (hv : P.Valid) (m : Vec) (hm : m ∈ simplex3) (hp : ∀ i, 0 < m i)
    (hmax : ∀ p ∈ simplex3, var3 u p - P.U S p ≤ var3 u m - P.U S m)
    (σ : ℝ) (hcurv : P.Curvature S (P.matrix (P.branch S m).1 (P.branch S m).2) σ) :
    MajorAt u m (P.grad S (P.matrix (P.branch S m).1 (P.branch S m).2) m)
      (axis m (σ*S.s 1)) := by
  let M := P.matrix (P.branch S m).1 (P.branch S m).2
  intro v hsum
  rw [axis_eval,hsum,zero_mul,sub_zero]
  filter_upwards [P.select_upper hv S m v,move_positive hp v] with t ht hmov
  have hs : move m v t ∈ simplex3 := by
    refine ⟨fun i => (hmov i).le,?_⟩
    simp only [move,Finset.sum_add_distrib,← Finset.mul_sum,hm.2,hsum,mul_zero,add_zero]
  rw [P.quad_move,P.select_eq] at ht
  linarith only [ht,hmax _ hs,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (hcurv v hsum)]

/-- The analytic maximum principle. A certified local profile bounds variance
for every probability vector, including boundary points. -/
theorem variance (Z : ZhouPlacement) (S : Shape) (hs : Scene Z S) (h : P.Ready S)
    (p : Vec) (hp : p ∈ simplex3) : var3 (zbSites Z) p ≤ P.U S p := by
  by_contra! hbad
  let u := zbSites Z
  let C := zb_catZero Z.X
  obtain ⟨m,hm,hmax⟩ := var3_max u C (P.U S) (P.contU S) p hp
  have hgap : P.U S m < var3 u m := by
    exact sub_pos.mp ((sub_pos.mpr hbad).trans_le (hmax p hp))
  have hin := P.interior h.1 S m hm (hgap.trans_le (hs.base m hm))
  have hpos (i : Fin 3) : 0 < m i := by
    rw [← S.cm m i]
    exact mul_pos (hin.pos i) (S.tp i)
  let i := (P.branch S m).1
  let j := (P.branch S m).2
  let M := P.matrix i j
  obtain ⟨hdet,σ,hσ,hcurv,helim⟩ := h.2.2 i j
  let b := σ*S.s 1
  let g := P.grad S M m
  have hpar : MajorAt u m g (axis m b) := P.support_at u S h.1 m hm hpos hmax σ hcurv
  obtain ⟨o,ho⟩ := var3_point u C hm
  have hpaid : Z.Q.diagonal (Finset.univ.image u) ≤ 1 := by
    have he : Finset.univ.image u = {Z.A,Z.B,Z.C} := by
      rw [fin3_image]
      change ({Z.A,Z.C,Z.B} : Finset Z.X) = _
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact he ▸ Z.norm
  have hzero : wt m (axis m b) = 0 := by rw [axis_eval,hm.2,one_mul,sub_self]
  have h0 : axis m b 0 - axis m b 1 = -b/2 := by
    unfold axis; dsimp; ring
  have h2 : axis m b 2 - axis m b 1 = b/2 := by
    unfold axis; dsimp; ring
  obtain ⟨z,ζ,d,hz,hd0,hd,hch⟩ := support_chords C Z.Q u hpaid o m g (axis m b)
    hm hpos ho hpar hzero b (mul_pos hσ (S.info 1).1) h0 h2
  let r := P.R S M m
  let n := P.N S M m
  let v := n/r
  have hds (i : Fin 3) := (hd i).trans (hs.upper i)
  have he : wt m g = 2*P.U S m := by
    rw [show g = P.grad S M m from rfl,P.euler,show P.quad S M m = _ from P.select_eq S m]
  have hg (a : Fin 3) : g a < dist o (u a)^2 + ∑ j, m j*dist o (u j)^2 := by
    change g a < radii u o a + energy u m o
    linarith only [he,ho,hgap,contact_gradient C u o m g (axis m b) hm hpos ho hpar a]
  have hdef : S.Deficit m d (P.fees (S.c m) r n) z ζ := S.deficit hm hpos hch (P.charge S M m) hg
  obtain ⟨hr,hb,hl,hu⟩ := P.fees_pos h.1 hdef hin hds
  have hrv : r*v = n := mul_div_cancel₀ _ hr.ne'
  have ha := P.active_sign h.1 h.2.1 (P.X (S.c m)) (P.Y (S.c m)) i j rfl hr
  have hw : P.Window i j v := by
    refine ⟨?_,?_,ha⟩
    · unfold v
      rw [← mul_div_assoc, le_div_iff₀ hr]
      exact hl.le
    · unfold v
      rw [← mul_div_assoc, div_le_iff₀ hr]
      exact hu.le
  exact P.incompatible S M m r n v rfl rfl hrv hr hb h.1.dp hdet z ζ d hdef
    (helim v z ζ d hw hz hd0 hds)
end Profile

end MinPlus38
end
