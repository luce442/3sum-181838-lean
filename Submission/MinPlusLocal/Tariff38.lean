import Submission.MinPlusLocal.Curvature
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

namespace Cert

def Offer.rho (o : Offer) : Vec := ![o.m.x,o.m.y,o.m.z]

def rawCredit (a : Vec) : ℝ :=
  (a 0+a 1+a 2)^2 - 2*(a 0^2+a 1^2+a 2^2)

def priceCredit (P : Profile) (a : Vec) : ℝ :=
  rawCredit a + (a 0+a 2-a 1)^2 - 4*P.penalty (P.X a) (P.Y a)

theorem Offer.rho_pos (o : Offer) {b : Bool} (h : o.valid b = true) :
    ∀ i, 0 < o.rho i := by
  unfold valid at h
  dsimp only at h
  obtain ⟨hx,hy,hz⟩ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  intro i
  fin_cases i
  · exact Int.cast_pos.mpr hx
  · exact Int.cast_pos.mpr hy
  · exact Int.cast_pos.mpr hz

theorem Offer.base_credit (o : Offer) (h : o.valid true = true) :
    (o.credit:ℝ) ≤ rawCredit o.rho := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,if_true] at h
  have he := (Int.cast_le (R := ℝ)).mpr h.2
  push_cast at he
  simp only [rawCredit,rho,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  linarith only [he]

theorem sign_active (P : Patch) (x y : ℝ) (X Y : ℤ)
    (hx : (X:ℝ) = 2*N*x) (hy : (Y:ℝ) = 2*N*y) :
    let R := P.a*X + P.b*Y
    let T := P.b*X + P.f*Y
    P.real.active x y = (decide (N*T+P.l*R ≤ 0),decide (P.r*R ≤ N*T)) := by
  intro R T
  have hn := Npos
  have h1 : (R:ℝ) = (2*(N:ℝ)^2)*P.real.core.fst x y := by
    simp only [R,Patch.real,Mat.fst]
    push_cast; rw [hx,hy]; field_simp
  have h2 : (T:ℝ) = (2*(N:ℝ)^2)*P.real.core.snd x y := by
    simp only [T,Patch.real,Mat.snd]
    push_cast; rw [hx,hy]; field_simp
  have he : (↑(N*T+P.l*R : ℤ):ℝ) = -(2*(N:ℝ)^3)*P.real.left x y := by
    push_cast
    rw [h1,h2]
    unfold Profile.left
    change _ = -(2*(N:ℝ)^3)*(-P.real.core.snd x y - P.l/(N:ℝ)*P.real.core.fst x y)
    field_simp
    ring
  have hf : (↑(N*T-P.r*R : ℤ):ℝ) = 2*(N:ℝ)^3*P.real.right x y := by
    push_cast
    rw [h1,h2]
    unfold Profile.right
    change _ = 2*(N:ℝ)^3*(P.real.core.snd x y-P.r/(N:ℝ)*P.real.core.fst x y)
    field_simp
  have h3 : 0 < 2*(N:ℝ)^3 := by positivity
  unfold Profile.active
  congr 1
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,← Int.cast_nonpos (R := ℝ),he,neg_mul,neg_nonpos]
    exact (mul_nonneg_iff_of_pos_left h3).symm
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,show (P.r*R ≤ N*T) ↔ 0 ≤ N*T-P.r*R from sub_nonneg.symm,← Int.cast_nonneg_iff (R := ℝ),hf]
    exact (mul_nonneg_iff_of_pos_left h3).symm
end Cert

namespace Cert
theorem penalty_scaled (P : Patch) (x y : ℝ) (X Y : ℤ)
    (hx : (X:ℝ) = 2*N*x) (hy : (Y:ℝ) = 2*N*y) :
    let R := P.a*X+P.b*Y
    let T := P.b*X+P.f*Y
    let H := P.mat (decide (N*T+P.l*R ≤ 0)) (decide (P.r*R ≤ N*T))
    (↑(H.a*X*X+2*H.b*X*Y+H.f*Y*Y : ℤ) : ℝ) =
      4*M*(N:ℝ)^2*P.real.penalty x y := by
  intro R T H
  have he : P.real.penalty x y = H.real.val x y := by
    rw [← P.real.active_val x y,sign_active P x y X Y hx hy]
    exact congrArg (fun z : Mat => z.val x y) (real_mat P _ _).symm
  rw [he]
  push_cast
  rw [hx,hy]
  simp only [MatrixI.real,Mat.val]
  have hm := Mpos
  field_simp; ring

theorem Offer.corrected_credit (o : Offer) (h : o.valid false = true) :
    (o.credit:ℝ) ≤ priceCredit (region o.g).p.real o.rho := by
  let P := (region o.g).p
  let m := o.m
  let K := (m.x+m.y+m.z)*(m.x+m.y+m.z)-2*(m.x*m.x+m.y*m.y+m.z*m.z)
  let B := m.x+m.z-m.y
  let X := N*B-P.D*m.y
  let Y := N*(m.z-m.x)-P.c*m.y
  let R := P.a*X+P.b*Y
  let T := P.b*X+P.f*Y
  let H := P.mat (decide (N*T+P.l*R ≤ 0)) (decide (P.r*R ≤ N*T))
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,if_false] at h
  have hh : H.a*X*X+2*H.b*X*Y+H.f*Y*Y ≤ (K+B*B-o.credit)*M*N*N := h.2.1
  have hb : (B:ℝ) = o.rho 0+o.rho 2-o.rho 1 := by unfold B m; push_cast; rfl
  have hn := Npos
  have hx : (X:ℝ) = 2*N*P.real.X o.rho := by
    unfold X
    push_cast; rw [hb]
    simp only [Profile.X,rho,Patch.real,m,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    field_simp; ring
  have hy : (Y:ℝ) = 2*N*P.real.Y o.rho := by
    unfold Y
    push_cast
    simp only [Profile.Y,rho,Patch.real,m,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    field_simp
  have hk : (K:ℝ) = rawCredit o.rho := by
    simp only [rawCredit,rho,m,K,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    push_cast; ring
  have hh' := (Int.cast_le (R := ℝ)).mpr hh
  rw [penalty_scaled P _ _ _ _ hx hy] at hh'
  push_cast at hh'
  rw [hk,hb] at hh'
  have hm := Mpos
  apply (mul_le_mul_iff_right₀ (show 0 < (M:ℝ)*(N:ℝ)^2 by positivity)).mp
  change _ ≤ _ * priceCredit P.real o.rho
  unfold priceCredit
  linarith only [hh']
end Cert

namespace Shape
variable (S : Shape)

def loads (a : Vec) : Vec := fun i => a i*S.t i
def total (a : Vec) : ℝ := S.loads a 0+S.loads a 1+S.loads a 2
def mass (a : Vec) : Vec := fun i => S.loads a i/S.total a

theorem loads_pos {a : Vec} (ha : ∀ i, 0 < a i) (i : Fin 3) :
    0 < S.loads a i := mul_pos (ha i) (S.tp i)

theorem total_pos {a : Vec} (ha : ∀ i, 0 < a i) : 0 < S.total a :=
  add_pos (add_pos (S.loads_pos ha 0) (S.loads_pos ha 1)) (S.loads_pos ha 2)

theorem mass_pos {a : Vec} (ha : ∀ i, 0 < a i) (i : Fin 3) :
    0 < S.mass a i := div_pos (S.loads_pos ha i) (S.total_pos ha)

theorem mass_simplex {a : Vec} (ha : ∀ i, 0 < a i) : S.mass a ∈ simplex3 := by
  refine ⟨fun i => (S.mass_pos ha i).le,?_⟩
  rw [Fin.sum_univ_three]
  unfold mass
  rw [← add_div,← add_div]
  exact div_self (S.total_pos ha).ne'

theorem c_mass (a : Vec) (i : Fin 3) : S.c (S.mass a) i = a i/S.total a := by
  have hi := S.tp i
  unfold c mass loads
  rw [div_right_comm,mul_div_cancel_right₀ _ hi.ne']

def edgeSq (q : Vec) : ℝ :=
  S.s 0^2*q 1*q 2 + S.s 1^2*q 0*q 2 + S.s 2^2*q 0*q 1

def budget (a : Vec) (K : ℝ) : ℝ :=
  4*S.edgeSq (S.loads a) - K*S.G

theorem V_mass (a : Vec) (ha : ∀ i, 0 < a i) :
    4*S.total a^2 * S.V (S.mass a) = S.budget a (Cert.rawCredit a) := by
  have hr := S.total_pos ha
  rw [V_formula,c_mass,c_mass,c_mass]
  unfold budget edgeSq mass Cert.rawCredit G
  field_simp; ring

theorem budget_mono (a : Vec) {x y : ℝ} (h : x ≤ y) : S.budget a y ≤ S.budget a x := by
  unfold budget
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h S.gp.le) _
end Shape

namespace Profile
variable (P : Profile)

theorem scale_penalty (x y t : ℝ) (ht : 0 ≤ t) :
    P.penalty (t*x) (t*y) = t^2*P.penalty x y := by
  have hl : P.left (t*x) (t*y) = t*P.left x y := by unfold left Mat.fst Mat.snd; ring
  have hr : P.right (t*x) (t*y) = t*P.right x y := by unfold right Mat.fst Mat.snd; ring
  have hm (x : ℝ) : max 0 (t*x) = t*(max 0 x) := by rw [mul_max_of_nonneg _ _ ht,mul_zero]
  rw [penalty,hl,hr,hm,hm,penalty]
  unfold Mat.val; ring

theorem U_mass (S : Shape) (a : Vec) (ha : ∀ i, 0 < a i) :
    4*S.total a^2 * P.U S (S.mass a) = S.budget a (Cert.priceCredit P a) := by
  let R := S.total a
  have hR : 0 < R := S.total_pos ha
  have hX : P.X (S.c (S.mass a)) = R⁻¹*P.X a := by
    unfold X; simp only [Shape.c_mass,div_eq_mul_inv,R]; ring
  have hY : P.Y (S.c (S.mass a)) = R⁻¹*P.Y a := by
    unfold Y; simp only [Shape.c_mass,div_eq_mul_inv,R]; ring
  have hb : S.b (S.mass a) = R⁻¹*((a 0+a 2-a 1)/2) := by
    unfold Shape.b; simp only [Shape.c_mass,div_eq_mul_inv,R]; ring
  have he := S.V_mass a ha
  rw [Shape.V,hb] at he
  rw [U,hX,hY,P.scale_penalty _ _ _ (inv_nonneg.mpr hR.le)]
  change 4*R^2*_ = _ at he ⊢
  unfold Shape.budget at he ⊢
  unfold Cert.priceCredit
  field_simp at he ⊢
  linarith only [he]
end Profile

/-- Integer units of the spectral tariff in Aim38. -/
def weights38 : Vec := ![693330812474,1403233666666,897535797026]
def pressure (q : Vec) : ℝ :=
  weights38 0^2*q 1*q 2 + weights38 1^2*q 0*q 2 + weights38 2^2*q 0*q 1
def available (S : Shape) : ℝ :=
  1613451594034 - 266792479290*S.s 1 - 204204984554*S.s 2

theorem available_pos (S : Shape) : 0 < available S := by
  unfold available; linarith only [(S.info 1).2.1,(S.info 2).2.1]

namespace Cert
def Offer.margin (o : Offer) (S : Shape) : ℝ :=
  let q := S.loads o.rho
  4*(available S)^2*S.total o.rho*q 0*q 1*q 2 - pressure q*S.budget o.rho o.credit

theorem bill_encoded {W : ℕ} {G : Form} {S : Shape} {D : ℝ} {u : Vec}
    (v : Values W 18 u G S D) (o : Offer) :
    Enc W 18 u 18 (bill o G) (D^6 * o.margin S) := by
  let q := S.loads o.rho
  have hX := (v.T0.scale o.m.x).congr (y := D*q 0)
    (by change _ = D*((o.m.x:ℝ)*S.t 0); ring)
  have hY := (v.T1.scale o.m.y).congr (y := D*q 1)
    (by change _ = D*((o.m.y:ℝ)*S.t 1); ring)
  have hZ := (v.T2.scale o.m.z).congr (y := D*q 2)
    (by change _ = D*((o.m.z:ℝ)*S.t 2); ring)
  have hr := ((hX.add hY).add hZ).congr (y := D*S.total o.rho)
    (by unfold Shape.total q; ring)
  have hw := ((((hY.mul hZ).scale (693330812474*693330812474)).add
    ((hX.mul hZ).scale (1403233666666*1403233666666))).add
      ((hX.mul hY).scale (897535797026*897535797026))).congr (y := D^2*pressure q)
    (by simp only [pressure,weights38,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]; push_cast; ring)
  have hV := ((((((v.S0.sq.mul hY).mul hZ).add ((v.S1.sq.mul hX).mul hZ)).add
    ((v.S2.sq.mul hX).mul hY)).scale 4).sub
      ((((v.E.mul v.T0).mul v.T1).mul v.T2).scale o.credit)).congr
    (y := D^4*S.budget o.rho o.credit)
    (by unfold Shape.budget Shape.edgeSq Shape.G q; push_cast; ring)
  have hC := (((v.den.scale 1613451594034).sub (v.S1.scale 266792479290)).sub
    (v.S2.scale 204204984554)).congr (y := D*available S) (by unfold available; push_cast; ring)
  have hT := ((((hC.sq.mul hr).mul hX).mul hY).mul hZ).scale 4
  exact (hT.sub (hw.mul hV)).congr (by unfold Offer.margin q; push_cast; ring)

theorem bill_ok {W : ℕ} {G : Form} {S : Shape} {D : ℝ}
    (hD : 0 < D) {u : Vec} (hu : ∀ i, 0 ≤ u i) (hW : 1 ≤ W)
    (v : Values W 18 u G S D) (o : Offer) (h : (bill o G).ok W 18 = true) :
    0 ≤ o.margin S :=
  nonneg_of_mul_nonneg_right ((bill_encoded v o).nonneg hW le_rfl hu h) (pow_pos hD _)
end Cert

def Paid (Z : ZhouPlacement) : Prop :=
  ∃ o : Z.X, 266792479290*dist Z.B Z.A + 204204984554*dist Z.A Z.C +
    (693330812474*dist o Z.A + 1403233666666*dist o Z.C + 897535797026*dist o Z.B) ≤ 1613451594034

theorem cauchy_three (m w x : Vec) (hm : ∀ i, 0 < m i) :
    (∑ i, w i*x i)^2 ≤ (∑ i, m i*x i^2)*(∑ i, w i^2/m i) := by
  let a := fun i => √(m i)*x i
  let b := fun i => w i/√(m i)
  have h0 (i : Fin 3) : a i*b i = w i*x i := by
    have hp := Real.sqrt_pos.mpr (hm i)
    unfold a b; field_simp
  have h1 (i : Fin 3) : a i^2 = m i*x i^2 := by
    unfold a; rw [mul_pow,Real.sq_sqrt (hm i).le]
  have h2 (i : Fin 3) : b i^2 = w i^2/m i := by
    unfold b; rw [div_pow,Real.sq_sqrt (hm i).le]
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa only [h0,h1,h2] using ht

theorem pressure_mass (S : Shape) (a : Vec) (ha : ∀ i, 0 < a i) :
    let q := S.loads a
    (∑ i, weights38 i^2/S.mass a i) = pressure q * S.total a / (q 0*q 1*q 2) := by
  intro q
  have h0 : 0 < q 0 := S.loads_pos ha _
  have h1 : 0 < q 1 := S.loads_pos ha _
  have h2 : 0 < q 2 := S.loads_pos ha _
  have hR := S.total_pos ha
  rw [Fin.sum_univ_three]
  unfold Shape.mass pressure
  change weights38 0^2/(q 0/S.total a)+weights38 1^2/(q 1/S.total a)+
    weights38 2^2/(q 2/S.total a) = _
  field_simp

theorem pay (Z : ZhouPlacement) (S : Shape) (hs : Scene Z S)
    (o : Cert.Offer) (hp : ∀ i, 0 < o.rho i) (h : 0 ≤ o.margin S)
    (hv : 4*S.total o.rho^2 * var3 (zbSites Z) (S.mass o.rho) ≤ S.budget o.rho o.credit) :
    Paid Z := by
  let m := S.mass o.rho
  let q := S.loads o.rho
  let R := S.total o.rho
  let F := var3 (zbSites Z) m
  have h0 : 0 < q 0 := S.loads_pos hp _
  have h1 : 0 < q 1 := S.loads_pos hp _
  have h2 : 0 < q 2 := S.loads_pos hp _
  have hR : 0 < R := S.total_pos hp
  have hw : 0 ≤ pressure q := by unfold pressure; positivity
  have he : F*(∑ i, weights38 i^2/m i) ≤ available S^2 := by
    have H : (∑ i, weights38 i^2/m i) = pressure q*R/(q 0*q 1*q 2) := pressure_mass S _ hp
    rw [H,← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ (show 0 < 4*R by positivity)).mp
    change 4*R^2*F ≤ _ at hv
    change 0 ≤ 4*available S^2*R*q 0*q 1*q 2-pressure q*S.budget o.rho o.credit at h
    linarith only [h,mul_le_mul_of_nonneg_left hv hw]
  obtain ⟨p,heq⟩ := var3_point (zbSites Z) (zb_catZero Z.X) (S.mass_simplex hp)
  let x : Vec := fun i => dist p (zbSites Z i)
  have hv' : (∑ i, m i*x i^2) = F := heq
  have hc := cauchy_three m weights38 x (S.mass_pos hp)
  rw [hv'] at hc
  have hb : (∑ i, weights38 i*x i) ≤ available S := by
    exact (le_abs_self _).trans ((sq_le_sq.mp (hc.trans he)).trans_eq (abs_of_pos (available_pos S)))
  have hb' : dist Z.B Z.A ≤ S.s 1 := (dist_comm _ _).le.trans (hs.upper 1)
  have hc' : dist Z.A Z.C ≤ S.s 2 := hs.upper 2
  rw [Fin.sum_univ_three] at hb
  change 693330812474*dist p Z.A + 1403233666666*dist p Z.C +
      897535797026*dist p Z.B ≤ available S at hb
  unfold available at hb
  exact ⟨p,by linarith only [hb,hb',hc']⟩

namespace Cert

theorem leaf_paid {z : Cell} {a h : ℕ} (hw : leaf z a h = true)
    (u : Vec) (hu : ∀ i, 0 ≤ u i) (r : Vec) (hz : z.read u = r) (hr : ∀ i, 0 < r i)
    (Z : ZhouPlacement) (hs : Scene Z (Shape.ofZ r hr)) : Paid Z := by
  let S := Shape.ofZ r hr
  let o := offer a
  let R := region o.g
  let D := fDelta (r 0) (r 1) (r 2)
  have hD : 0 < D := zb_fDelta_pos _ _ _ (hr 0) (hr 1) (hr 2)
  simp only [leaf,Bool.and_eq_true,Bool.or_eq_true] at hw
  obtain ⟨⟨hv,hb⟩,hcases⟩ := hw
  have hbill := bill_ok hD hu (show 1 ≤ w18 h by unfold w18; omega)
    (form_sound _ _ u z r hz hr) o hb
  have hp : ∀ i, 0 < o.rho i := o.rho_pos hv
  have hm := S.mass_simplex hp
  apply pay Z S hs o hp hbill
  by_cases h0 : (a == 0) = true
  · rw [h0] at hv
    calc
      _ ≤ 4*S.total o.rho^2 * S.V (S.mass o.rho) :=
        mul_le_mul_of_nonneg_left (hs.base _ hm) (by positivity)
      _ = _ := S.V_mass _ hp
      _ ≤ _ := S.budget_mono _ (o.base_credit hv)
  · have hn : (a == 0) = false := by simpa using h0
    rw [hn] at hv
    obtain ⟨⟨hfit,hff⟩,hrest⟩ := hcases.resolve_left h0
    have hf := fits_ok hD hu (show 1 ≤ w3 h by unfold w3; omega)
      (form_sound _ _ u z r hz hr) R.g hfit R.mid.ang
    have hready : R.p.real.Ready S := ready_of_forms (o := o) hD hu
      (show 1 ≤ w30 h by unfold w30; omega) (form_sound _ _ u z r hz hr) hv hf hff hrest
    calc
      _ ≤ 4*S.total o.rho^2 * R.p.real.U S (S.mass o.rho) :=
        mul_le_mul_of_nonneg_left (R.p.real.variance Z S hs hready _ hm) (by positivity)
      _ = _ := R.p.real.U_mass S _ hp
      _ ≤ _ := S.budget_mono _ (o.corrected_credit hv)
end Cert

end MinPlus38
end
