import Submission.MinPlusLocal.RegionSound
import Submission.MinPlusLocal.PackSound
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

namespace Cert
structure Values (W t : ℕ) (u : Vec) (v : Form) (S : Shape) (D : ℝ) : Prop where
  den : Enc W t u 3 v.den D
  E : Enc W t u 3 v.E (D*S.e)
  S0 : Enc W t u 3 v.S.x (D*S.s 0)
  S1 : Enc W t u 3 v.S.y (D*S.s 1)
  S2 : Enc W t u 3 v.S.z (D*S.s 2)
  T0 : Enc W t u 3 v.T.x (D*S.t 0)
  T1 : Enc W t u 3 v.T.y (D*S.t 1)
  T2 : Enc W t u 3 v.T.z (D*S.t 2)

theorem Enc.congr {W t d : ℕ} {u : Vec} {a : Code} {x y : ℝ}
    (h : Enc W t u d a x) (he : x = y) : Enc W t u d a y := he ▸ h

theorem form_sound (W t : ℕ) (u : Vec) (z : Cell) (r : Vec)
    (hz : z.read u = r) (hr : ∀ i, 0 < r i) :
    Values W t u (forms (Code.pack W t z)) (Shape.ofZ r hr) (fDelta (r 0) (r 1) (r 2)) := by
  let S := Shape.ofZ r hr
  let D := fDelta (r 0) (r 1) (r 2)
  let Z := r 0+r 1+r 2
  have hD : 0 < D := zb_fDelta_pos _ _ _ (hr 0) (hr 1) (hr 2)
  have hside (i : Fin 3) : D*S.s i = Z*r i*(Z-r i) := by
    rw [Shape.ofZ_side]
    change D*(fS _ _ _ _/D) = _
    rw [mul_div_cancel₀ _ hD.ne']
    unfold fS fZ Z; ring
  have he : D*S.e = 2*(r 0*r 1*r 2) := by
    rw [S.excess,mul_sub,mul_add,mul_add,hside,hside,hside]
    unfold D Z fDelta fZ; ring
  have ht (i : Fin 3) : D*S.t i = 2*(Z*r i*(Z-r i))-2*(r 0*r 1*r 2) := by
    unfold Shape.t; linarith only [hside i,he]
  have hw := enc_pack W t z u
  rw [hz] at hw
  obtain ⟨a,b,c⟩ := hw
  have hsum := (a.add b).add c
  have hs0 := (hsum.mul a).mul (hsum.sub a)
  have hs1 := (hsum.mul b).mul (hsum.sub b)
  have hs2 := (hsum.mul c).mul (hsum.sub c)
  have he2 := ((a.mul b).mul c).scale 2
  change Values W t u _ S D
  constructor
  · exact (((a.add b).mul (b.add c)).mul (c.add a)).congr (by unfold D fDelta fZ; ring)
  · exact he2.congr (by rw [he]; norm_num)
  · exact hs0.congr (hside _).symm
  · exact hs1.congr (hside _).symm
  · exact hs2.congr (hside _).symm
  · exact ((hs0.scale 2).sub he2).congr (by rw [ht]; norm_num [Z])
  · exact ((hs1.scale 2).sub he2).congr (by rw [ht]; norm_num [Z])
  · exact ((hs2.scale 2).sub he2).congr (by rw [ht]; norm_num [Z])
end Cert

namespace Cert

theorem fits_ok {W : ℕ} {G : Form} {S : Shape} {D : ℝ}
    (hD : 0 < D) {u : Vec} (hu : ∀ i, 0 ≤ u i) (hW : 1 ≤ W)
    (hv : Values W 3 u G S D)
    (g : RangeI) (h : fits W g G = true) (A : Slope) : (g.angle A).Fits S := by
  simp only [fits,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩ := h
  have he := hv.E.scale N
  have hs := (hv.S0.sub hv.S2).scale N
  have hn := Npos
  refine ⟨?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have H := ((hv.den.scale g.eps).sub he).nonneg hW (by decide) hu h0
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.den.scale g.small).sub (hv.S1.scale N)).nonneg hW (by decide) hu h1
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.S0.scale N).sub (hv.den.scale g.big)).nonneg hW (by decide) hu h2
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.S2.scale N).sub (hv.den.scale g.big)).nonneg hW (by decide) hu h3
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := (he.sub (hv.T0.scale g.lo)).nonneg hW (by decide) hu h4
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.T0.scale g.hi).sub he).nonneg hW (by decide) hu h5
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := (he.sub (hv.T2.scale g.lo)).nonneg hW (by decide) hu h6
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.T2.scale g.hi).sub he).nonneg hW (by decide) hu h7
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := (he.sub (hv.T1.scale g.elo)).nonneg hW (by decide) hu h8
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.T1.scale g.ehi).sub he).nonneg hW (by decide) hu h9
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := (hs.sub (hv.E.scale g.neg)).nonneg hW (by decide) hu h10
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
  · have H := ((hv.E.scale g.pos).sub hs).nonneg hW (by decide) hu h11
    simp only [RangeI.angle]
    field_simp
    apply (mul_le_mul_iff_right₀ hD).mp
    linarith only [H]
end Cert

def Mat.cross (m : Mat) (x y z w : ℝ) := m.a*x*z+m.b*(x*w+y*z)+m.c*y*w

def Profile.axes (P : Profile) (m : Mat) (σ : ℝ) (S : Shape) : Mat :=
  let x := S.t 0
  let y := S.t 1
  let z := S.t 2
  let l := (1+P.D)*x+y
  let r := (1+P.D)*z+y
  let a := P.c*x-y
  let b := P.c*z+y
  let H := S.e*x*z
  let t := σ^2*S.s 1^2
  let j := y*x^2*(4*S.s 2^2-t) - H*m.cross l a l a
  let k := y*z^2*(4*S.s 0^2-t) - H*m.cross r b r b
  let u := y*x*z*(2*(S.s 0^2+S.s 2^2-(S.s 1-S.e)^2)+t) - H*m.cross l a r b
  ⟨j,u,k⟩

namespace Cert
open Code

theorem quad_val {W t : ℕ} {u : Vec} {a b c d : Code} {x y z w : ℝ} {D : ℝ}
    (m : MatrixI) (ha : Enc W t u 3 a (D*x)) (hb : Enc W t u 3 b (D*y))
    (hc : Enc W t u 3 c (D*z)) (hd : Enc W t u 3 d (D*w)) :
    Enc W t u 6 (quadI m a b c d) (M*D^2*m.real.cross x y z w) := by
  have h := ((((ha.mul hc).scale m.a).add (((ha.mul hd).add (hb.mul hc)).scale m.b))).add
    ((hb.mul hd).scale m.f)
  apply h.congr
  have hm := Mpos
  simp only [MatrixI.real,Mat.cross]
  field_simp

theorem axes_val {W t : ℕ} {G : Form} {S : Shape} {D : ℝ} {u : Vec}
    (v : Values W t u G S D) (P : Patch) (m : MatrixI) (σ : ℤ) :
    let q := axes P m σ G
    let A := P.real.axes m.real (σ / (N:ℝ)) S
    let k := D^5*(N:ℝ)^2*M
    Enc W t u 15 q.x (k*A.a) ∧ Enc W t u 15 q.y (k*A.c) ∧ Enc W t u 15 q.z (k*A.b) := by
  intro q A k
  let l := (1+P.real.D)*S.t 0 + S.t 1
  let r := (1+P.real.D)*S.t 2 + S.t 1
  let a := P.real.c*S.t 0 - S.t 1
  let b := P.real.c*S.t 2 + S.t 1
  let e := D*(N:ℝ)
  have hn := Npos
  have hl := (((v.T0.scale (N+P.D)).add (v.T1.scale N))).congr
    (y := e*l) (by simp only [e,l,Patch.real]; push_cast; field_simp)
  have hr := (((v.T2.scale (N+P.D)).add (v.T1.scale N))).congr
    (y := e*r) (by simp only [e,r,Patch.real]; push_cast; field_simp)
  have ha := ((v.T0.scale P.c).sub (v.T1.scale N)).congr
    (y := e*a) (by simp only [e,a,Patch.real]; field_simp)
  have hb := ((v.T2.scale P.c).add (v.T1.scale N)).congr
    (y := e*b) (by simp only [e,b,Patch.real]; field_simp)
  have hH := (v.E.mul v.T0).mul v.T2
  have hF := v.T1.scale M
  have ht := v.S1.sq.scale (σ*σ)
  have h0 := (((hF.mul v.T0).mul v.T0).mul ((v.S2.sq.scale (4*N*N)).sub ht)).sub
    (hH.mul (quad_val m hl ha hl ha))
  have h2 := (((hF.mul v.T2).mul v.T2).mul ((v.S0.sq.scale (4*N*N)).sub ht)).sub
    (hH.mul (quad_val m hr hb hr hb))
  have h02 := (((hF.mul v.T0).mul v.T2).mul
      ((((v.S0.sq.add v.S2.sq).sub (v.S1.sub v.E).sq).scale (2*N*N)).add ht)).sub
    (hH.mul (quad_val m hl ha hr hb))
  refine ⟨h0.congr ?_,h2.congr ?_,h02.congr ?_⟩
  all_goals
    simp only [e,k,A,Profile.axes,l,r,a,b]
    push_cast
    field_simp

theorem turns_ok {W : ℕ} {G : Form} {S : Shape} {D : ℝ}
    (hD : 0 < D) {u : Vec} (hu : ∀ i, 0 ≤ u i) (hW : 1 ≤ W)
    (v : Values W 30 u G S D) (R : Region) (i j : Bool) (h : turns W R i j G = true) :
    let m := R.p.real.matrix i j
    let A := R.p.real.axes m (R.g.angle (R.slab i j).ang).σ S
    0 ≤ A.a ∧ 0 ≤ A.c ∧ 0 ≤ A.det := by
  intro m A
  simp only [turns,Bool.and_eq_true] at h
  obtain ⟨h0,h1,h2⟩ := axes_val v R.p (R.p.mat i j) (R.slab i j).ang.σ
  have hh0 := h0.nonneg hW (by decide) hu h.1.2
  have hh1 := h1.nonneg hW (by decide) hu h.2
  have hh2 := ((h0.mul h1).sub h2.sq).nonneg hW (by decide) hu h.1.1
  rw [real_mat] at hh0 hh1 hh2
  let k := D^5*(N:ℝ)^2*M
  have hk : 0 < k := by have := Npos; have := Mpos; unfold k; positivity
  refine ⟨nonneg_of_mul_nonneg_right hh0 hk,nonneg_of_mul_nonneg_right hh1 hk,?_⟩
  change 0 ≤ k*A.a*(k*A.c)-(k*A.b)^2 at hh2
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hk)
  unfold Mat.det; linarith only [hh2]
end Cert

theorem Mat.psd (A : Mat) (h0 : 0 ≤ A.a) (h1 : 0 ≤ A.c) (hd : 0 ≤ A.det) (x y : ℝ) :
    0 ≤ A.val x y := by
  rcases h0.eq_or_lt with h|h
  · have hb : A.b = 0 := by unfold det at hd; rw [← h,zero_mul] at hd; nlinarith
    simp only [val,hb,← h,zero_mul,mul_zero,add_zero,zero_add]
    exact mul_nonneg h1 (sq_nonneg _)
  · apply nonneg_of_mul_nonneg_right _ h
    unfold det at hd
    unfold val
    linarith only [sq_nonneg (A.a*x+A.b*y),mul_nonneg hd (sq_nonneg y)]

theorem Mat.expand (m : Mat) (a b c d x y : ℝ) :
    m.val (a*x+c*y) (b*x+d*y) =
      m.cross a b a b*x^2 + 2*m.cross a b c d*x*y + m.cross c d c d*y^2 := by
  unfold val cross; ring

theorem Profile.curvature (P : Profile) (S : Shape) (M : Mat) (σ : ℝ)
    (h : let A := P.axes M σ S
         0 ≤ A.a ∧ 0 ≤ A.c ∧ 0 ≤ A.det) : P.Curvature S M σ := by
  intro v hv
  let x := S.c v 0
  let y := S.c v 2
  let l := (1+P.D)*S.t 0+S.t 1
  let r := (1+P.D)*S.t 2+S.t 1
  let a := P.c*S.t 0-S.t 1
  let b := P.c*S.t 2+S.t 1
  let X := P.X (S.c v)
  let Y := P.Y (S.c v)
  have h0 : x*S.t 0 = v 0 := S.cm _ _
  have h2 : y*S.t 2 = v 2 := S.cm _ _
  have ht : S.c v 1*S.t 1 = -(x*S.t 0+y*S.t 2) := by
    rw [h0,h2,S.cm]
    rw [Fin.sum_univ_three] at hv; linarith
  have hX : l*x+r*y = 2*S.t 1*X := by
    unfold l r X Profile.X
    unfold x y at *
    linear_combination (1+P.D)*ht
  have hY : a*x+b*y = 2*S.t 1*Y := by
    unfold a b Y Profile.Y
    unfold x y at *
    linear_combination P.c*ht
  have hM : M.cross l a l a*x^2 + 2*M.cross l a r b*x*y + M.cross r b r b*y^2 =
      4*S.t 1^2*M.val X Y := by
    rw [← M.expand,hX,hY]; unfold Mat.val; ring
  have hA := (P.axes M σ S).psd h.1 h.2.1 h.2.2 x y
  have he : (P.axes M σ S).val x y +
      4*S.t 1*(P.quad S M v+(σ*S.s 1*(v 2-v 0)/2)^2) = 0 := by
    have h1 : v 1 = -(x*S.t 0+y*S.t 2) := (S.cm _ _).symm.trans ht
    simp only [Mat.val,axes,quad,Shape.flat,Shape.G]
    rw [h1,← h0,← h2]
    unfold l r a b X Y Mat.val at hM
    linear_combination -(S.e*S.t 0*S.t 2)*hM
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<4) (S.tp 1))).mp
  linarith only [hA,he]

namespace Cert

def Offer.Simple (o : Offer) : Prop :=
  let R := region o.g
  R.p.kl = 0 ∧ R.p.kr = 0 ∧ R.left.ang.σ = R.mid.ang.σ ∧
    R.right.ang.σ = R.mid.ang.σ ∧ R.both.ang.σ = R.mid.ang.σ

theorem Offer.simple (o : Offer) (h : o.valid false = true) (hs : o.single = true) :
    o.Simple := by
  simp only [valid,hs,Bool.and_eq_true,Bool.not_true,Bool.false_or,decide_eq_true_eq,
    Bool.false_eq_true,if_false] at h
  exact h.2.2

theorem simple_turns {o : Offer} (h : o.Simple) (i j : Bool) (W : ℕ) (v : Form) :
    turns W (region o.g) i j v = turns W (region o.g) false false v := by
  let r := region o.g
  change r.p.kl = 0 ∧ r.p.kr = 0 ∧ r.left.ang.σ = r.mid.ang.σ ∧
    r.right.ang.σ = r.mid.ang.σ ∧ r.both.ang.σ = r.mid.ang.σ at h
  obtain ⟨hl,hr,h1,h2,h3⟩ := h
  change turns W r i j v = turns W r false false v
  cases i <;> cases j <;> simp [turns,Region.slab,Patch.mat,hl,hr,h1,h2,h3]

theorem ready_of_forms {W : ℕ} {o : Offer} {S : Shape} {v : Form} {D : ℝ}
    (hD : 0 < D) {u : Vec} (hu : ∀ i, 0 ≤ u i) (hW : 1 ≤ W)
    (hv : Values W 30 u v S D) (h : o.valid false = true)
    (hf : ((region o.g).g.angle (region o.g).mid.ang).Fits S)
    (hff : turns W (region o.g) false false v = true)
    (hrest : o.single = true ∨
      (turns W (region o.g) true false v = true ∧ turns W (region o.g) false true v = true) ∧
      turns W (region o.g) true true v = true) :
    (region o.g).p.real.Ready S := by
  refine (region o.g).ready (data_ok _) (data_full _) S hf ?_
  intro i j
  apply Profile.curvature
  refine turns_ok hD hu hW hv _ i j ?_
  rcases hrest with he|⟨⟨htf,hft⟩,htt⟩
  · rw [simple_turns (o.simple h he)]; exact hff
  cases i <;> cases j <;> assumption
end Cert

end MinPlus38
end
