import Submission.MinPlusLocal.Angle
import Submission.MinPlusLocal.Maximum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- Loss incurred by shortening a side by x times the excess. -/
def shrink (d x : ℝ) : ℝ := x*(1+d*(1-x))

namespace Shape
variable (S : Shape)
def ratio (i : Fin 3) : ℝ := S.e/S.t i

theorem shrink_le {l : Vec} (i : Fin 3) (hi : 0 ≤ l i) {x : ℝ} (hx : x ≤ S.short l i) :
    shrink (S.ratio i) x ≤ S.loss l i := by
  have he := S.pos
  have ht := S.tp i
  have hd : l i ≤ S.s i - S.e*x := by
    have h := (le_div_iff₀ he).mp hx
    linarith
  have hv : l i^2 ≤ (S.s i-S.e*x)^2 := pow_le_pow_left₀ hi hd 2
  rw [loss, le_div_iff₀ (mul_pos he ht),shrink,ratio]
  have e : x*(1+S.e/S.t i*(1-x))*(S.e*S.t i) =
      x*S.e*(S.t i + S.e*(1-x)) := by field_simp
  rw [e]
  unfold t
  linarith only [hv]

theorem edge_short {l : Vec} (i : Fin 3) : S.e * S.short l i = S.s i-l i :=
  mul_div_cancel₀ _ S.pos.ne'

theorem range_short {l d : Vec} {k : Fin 3} {z ζ : ℝ} (hc : Contact z ζ d k l)
    (hd : ∀ i, d i ≤ S.s i) (i : Fin 3) : 0 ≤ S.short l i :=
  div_nonneg (sub_nonneg.mpr ((hc.upper i).trans (hd i))) S.pos.le
end Shape

namespace Angle
variable (A : Angle)

def Planes (lo hi t x y u : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 2.4 ∧ 0 ≤ y ∧ y ≤ 2 ∧ 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ x+y+u ∧
  ((lo ≤ x-u ∧ A.K*(x-u-t) ≤ x+y+u-1 ∧
      A.K*(1.23*(x-u)-t-0.23*hi-A.b) ≤ x+y+u-1) ∨
    (x-u ≤ hi ∧ A.H*(x-u)-(A.H-A.K)*hi-A.K*t ≤ x+y+u-1))

theorem actual_planes (ha : A.Valid) {e D p q x y u lo hi t δ : ℝ}
    (he : 0 < e) (hD : D = e*(δ-(x-u))) (hd : lo ≤ δ ∧ δ ≤ hi)
    (hq : |p-q| ≤ e*(x+y+u-1)) (ht : δ-q/(A.K*e) ≤ t)
    (hx : 0 ≤ x ∧ x ≤ 2.4) (hy : 0 ≤ y ∧ y ≤ 2) (hu : 0 ≤ u ∧ u ≤ 1)
    (h : A.Estimate e D p) : A.Planes lo hi t x y u := by
  have hk := mul_pos ha.kp he
  have ht' : (δ-t)*(A.K*e) ≤ q := (le_div_iff₀ hk).mp (by linarith)
  have hz := (abs_le.mp hq).1
  have hn : 1 ≤ x+y+u := by
    apply (mul_le_mul_iff_right₀ he).mp
    linarith only [hq,abs_nonneg (p-q)]
  refine ⟨hx.1,hx.2,hy.1,hy.2,hu.1,hu.2,hn,?_⟩
  rcases le_total δ (x-u) with h1|h1
  · have hd0 : D ≤ 0 := hD.trans_le (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr h1))
    have hl := h.lower
    have hh := h.extra
    rw [abs_of_nonpos hd0,abs_of_nonpos (h.sign.2 hd0)] at hl hh
    refine Or.inl ⟨hd.1.trans h1,?_,?_⟩
    · apply (mul_le_mul_iff_right₀ he).mp
      rw [hD] at hl
      linarith only [ht',hz,hl]
    · apply (mul_le_mul_iff_right₀ he).mp
      rw [hD] at hh
      linarith only [ht',hz,hh,mul_le_mul_of_nonneg_left hd.2 hk.le]
  · have hd0 : 0 ≤ D := by rw [hD]; exact mul_nonneg he.le (sub_nonneg.mpr h1)
    have hh := h.upper
    rw [abs_of_nonneg hd0,abs_of_nonneg (h.sign.1 hd0),hD] at hh
    refine Or.inr ⟨h1.trans hd.2,?_⟩
    apply (mul_le_mul_iff_right₀ he).mp
    have hk' : 0 ≤ (A.H-A.K)*e := mul_nonneg (by linarith only [ha.hp,ha.slim]) he.le
    linarith only [ht',hz,hh,mul_le_mul_of_nonneg_left hd.2 hk']
end Angle

namespace Angle
variable (A : Angle)

theorem big_planes (ha : A.Valid) {lo hi t x y u : ℝ} (hl : lo ≤ hi) (hlo : -1 ≤ lo)
    (ht : -1 ≤ t) (hx : 0 ≤ x ∧ x ≤ 2.4)
    (hy : 0 ≤ y ∧ y ≤ 2) (hu : 0 ≤ u ∧ u ≤ 1)
    (hb : 2 ≤ x+y+u) : A.Planes lo hi t x y u := by
  have hX : x-u ≤ 2.4 := by linarith only [hx.2,hu.1]
  have hK : A.K*(x-u-t) ≤ x+y+u-1 := by
    have h0 : x-u-t ≤ 3.4 := by linarith only [hX,ht]
    linarith only [hb,ha.slim,mul_le_mul_of_nonneg_left h0 ha.kp.le]
  refine ⟨hx.1,hx.2,hy.1,hy.2,hu.1,hu.2,by linarith only [hb],?_⟩
  rcases le_total lo (x-u) with h|h
  · have h0 : 1.23*(x-u)-t-0.23*hi-A.b ≤ 4.2 := by
      linarith only [hX,ht,hlo,hl,ha.bp]
    exact Or.inl ⟨h,hK,by linarith only [hb,ha.slim,mul_le_mul_of_nonneg_left h0 ha.kp.le]⟩
  · have hH : 0 ≤ A.H-A.K := by linarith only [ha.hp,ha.slim]
    exact Or.inr ⟨h.trans hl,by
      linarith only [hK,mul_le_mul_of_nonneg_left (h.trans hl) hH]⟩

theorem unit_planes (ha : A.Valid) {lo hi t : ℝ} (hh : -1 ≤ hi) (ht : -1 ≤ t) :
    A.Planes lo hi t 0 0 1 := by
  refine ⟨le_rfl,by norm_num,le_rfl,by norm_num,zero_le_one,le_rfl,by norm_num,Or.inr ?_⟩
  have hH : 0 ≤ A.H-A.K := by linarith only [ha.hp,ha.slim]
  exact ⟨by linarith only [hh],by
    linarith only [mul_le_mul_of_nonneg_left hh hH,mul_le_mul_of_nonneg_left ht ha.kp.le]⟩

def offset (S : Shape) (ζ : ℝ) : ℝ :=
  (S.s 0 - S.s 2)/S.e - ζ/(A.K*S.e)

theorem clip (ha : A.Valid) (S : Shape) {z ζ : ℝ} {d l : Vec}
    {j k : Fin 3} (hj : j ≠ 1) (hjk : j ≠ k) (hk : k ≠ 1)
    (hd : ∀ i, d i ≤ S.s i) (hc : Contact z ζ d k l)
    {p q lo hi t : ℝ}
    (hp : A.Estimate S.e (l j-l k) p ∨ 2.4 < S.short l j ∨ 1 < S.short l k)
    (hq : |p-q| ≤ 2-(l 0+l 1+l 2))
    (hb : -1 ≤ lo) (hg : lo*S.e ≤ S.s j-S.s k ∧ S.s j-S.s k ≤ hi*S.e)
    (ht : -1 ≤ t) (ht' : (S.s j-S.s k)/S.e - q/(A.K*S.e) ≤ t) :
    ∃ x y, A.Planes lo hi t x y (min 1 (S.short d k)) ∧
      shrink (S.ratio j) x ≤ S.loss l j ∧ shrink (S.ratio 1) y ≤ S.loss l 1 ∧
      shrink (S.ratio k) (min 1 (S.short d k)) ≤ S.loss l k := by
  let u := min 1 (S.short d k)
  have h0 := S.range_short hc hd j
  have h1 := S.range_short hc hd 1
  have h2 := S.range_short hc hd k
  have he : S.short d k = S.short l k := by unfold Shape.short; rw [hc.fixed]
  have hu : 0 ≤ u ∧ u ≤ 1 :=
    ⟨le_min zero_le_one (he.symm ▸ h2),min_le_left _ _⟩
  have huw : u ≤ S.short l k := le_trans (min_le_right _ _) he.le
  have hs := S.shrink_le k (hc.nonneg k) huw
  have hδ : lo ≤ (S.s j-S.s k)/S.e ∧ (S.s j-S.s k)/S.e ≤ hi :=
    ⟨(le_div_iff₀ S.pos).mpr hg.1,(div_le_iff₀ S.pos).mpr hg.2⟩
  have hle := hδ.1.trans hδ.2
  by_cases hU : 1 < S.short l k
  · have hu1 : u = 1 := min_eq_left (by rw [he]; exact hU.le)
    exact ⟨0,0,by change A.Planes lo hi t 0 0 u; rw [hu1]; exact A.unit_planes ha (hb.trans hle) ht,
      S.shrink_le _ (hc.nonneg _) h0,S.shrink_le _ (hc.nonneg _) h1,hs⟩
  by_cases hX : 2.4 < S.short l j
  · refine ⟨2.4,0,A.big_planes ha hle hb ht ⟨by norm_num,le_rfl⟩ ⟨le_rfl,by norm_num⟩ hu
      (by linarith only [hu.1]),S.shrink_le _ (hc.nonneg _) hX.le,
      S.shrink_le _ (hc.nonneg _) h1,hs⟩
  by_cases hY : 2 < S.short l 1
  · refine ⟨0,2,A.big_planes ha hle hb ht ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ hu
      (by linarith only [hu.1]),S.shrink_le _ (hc.nonneg _) h0,
      S.shrink_le _ (hc.nonneg _) hY.le,hs⟩
  have hu' : u = S.short l k := by unfold u; rw [he,min_eq_right (not_lt.mp hU)]
  refine ⟨S.short l j,S.short l 1,?_,S.shrink_le _ (hc.nonneg _) le_rfl,
    S.shrink_le _ (hc.nonneg _) le_rfl,hs⟩
  apply A.actual_planes ha S.pos _ hδ _ ht' ⟨h0,not_lt.mp hX⟩ ⟨h1,not_lt.mp hY⟩ hu
    (hp.resolve_right (not_or.mpr ⟨hX,hU⟩))
  · rw [hu',mul_sub,mul_div_cancel₀ _ S.pos.ne',mul_sub,S.edge_short,S.edge_short]
    ring
  · have hu3 (f : Vec) : f j+f 1+f k = f 0+f 1+f 2 := by
      rw [← sum_three hj hjk hk.symm,Fin.sum_univ_three]
    rw [hu',mul_sub,mul_add,mul_add,S.edge_short,S.edge_short,S.edge_short]
    linarith only [hq,hu3 S.s,hu3 l,S.excess]
end Angle

namespace Angle
variable (A : Angle)

def LP (lo hi t : ℝ) (C R : Row) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ x y, A.Planes lo hi t x y u →
    ∀ (dx dy du : ℝ), A.dlo ≤ dx → dx ≤ A.dhi → A.elo ≤ dy → dy ≤ A.ehi →
      A.dlo ≤ du → du ≤ A.dhi →
    ∀ X Y U, shrink dx x ≤ X → shrink dy y ≤ Y → shrink du u ≤ U →
    0 ≤ C.test a b X Y U ∧ 0 ≤ R.test a b X Y U

def Cut (P : Profile) (M : Mat) (v : ℝ) : Prop :=
  ∃ t, -1 ≤ t ∧ t ≤ 1 ∧
    A.LP A.neg A.pos t (P.corner M 1 v) (P.ray 1) ∧
    A.LP (-A.pos) (-A.neg) (-t) (P.corner M (-1) v) (P.ray (-1))

theorem length_big (ha : A.Valid) (S : Shape) (hf : A.Fits S) {l : Vec}
    (h : S.short l 0 ≤ 2.4 ∧ S.short l 2 ≤ 1 ∨ S.short l 2 ≤ 2.4 ∧ S.short l 0 ≤ 1) :
    A.L ≤ l 0 ∧ A.L ≤ l 2 ∧ A.G ≤ l 0+l 2 := by
  have h0 := hf.big0
  have h2 := hf.big2
  unfold L G
  simp only [Shape.short,div_le_iff₀ S.pos] at h
  rcases h with h|h <;> refine ⟨?_,?_,?_⟩ <;>
    linarith only [ha.eps,h0,h2,hf.eps,h.1,h.2]

theorem LP.split {A : Angle} (ha : A.Valid) (S : Shape)
    {z ζ : ℝ} {d : Vec} {j k : Fin 3} (hj : j ≠ 1) (hjk : j ≠ k) (hk : k ≠ 1)
    (hd : ∀ i, d i ≤ S.s i) {s lo hi t v q : ℝ} {P : Profile} {M : Mat}
    (hb : -1 ≤ lo) (hg : lo*S.e ≤ S.s j-S.s k ∧ S.s j-S.s k ≤ hi*S.e)
    (ht : -1 ≤ t) (ht' : (S.s j-S.s k)/S.e - q/(A.K*S.e) ≤ t)
    (lp : A.LP lo hi t (P.corner M s v) (P.ray s))
    (h1 : A.elo*S.t 1 ≤ S.e ∧ S.e ≤ A.ehi*S.t 1)
    (hJ : A.dlo*S.t j ≤ S.e ∧ S.e ≤ A.dhi*S.t j)
    (hK : A.dlo*S.t k ≤ S.e ∧ S.e ≤ A.dhi*S.t k)
    (hp : ∀ l, Contact z ζ d k l → ∃ p,
      (S.short l j ≤ 2.4 → S.short l k ≤ 1 → A.Estimate S.e (l j-l k) p) ∧
      |p-q| ≤ 2-(l 0+l 1+l 2)) : P.Separates S M s v z ζ d j k := by
  have hu : 0 ≤ min 1 (S.short d k) :=
    le_min zero_le_one (div_nonneg (sub_nonneg.mpr (hd k)) S.pos.le)
  obtain ⟨a,b,ha',hb',h⟩ := lp _ hu (min_le_left _ _)
  refine ⟨a,b,ha',hb',?_⟩
  intro l hc
  obtain ⟨p,hp',hq⟩ := hp l hc
  have he : A.Estimate S.e (l j-l k) p ∨ 2.4 < S.short l j ∨ 1 < S.short l k := by
    by_cases hv : 2.4 < S.short l j
    · exact Or.inr (Or.inl hv)
    by_cases hw : 1 < S.short l k
    · exact Or.inr (Or.inr hw)
    exact Or.inl (hp' (not_lt.mp hv) (not_lt.mp hw))
  obtain ⟨x,y,hpl,hx,hy,hu'⟩ := A.clip ha S hj hjk hk hd hc he hq hb hg ht ht'
  exact h x y hpl (S.ratio j) (S.ratio 1) (S.ratio k)
    ((le_div_iff₀ (S.tp j)).mpr hJ.1) ((div_le_iff₀ (S.tp j)).mpr hJ.2)
    ((le_div_iff₀ (S.tp 1)).mpr h1.1) ((div_le_iff₀ (S.tp 1)).mpr h1.2)
    ((le_div_iff₀ (S.tp k)).mpr hK.1) ((div_le_iff₀ (S.tp k)).mpr hK.2)
    _ _ _ hx hy hu'

theorem eliminate (ha : A.Valid) (S : Shape) (hf : A.Fits S)
    (P : Profile) (M : Mat) (v z ζ : ℝ) (d : Vec) (hcut : A.Cut P M v)
    (hz : A.σ*S.s 1 ≤ z) (hd : ∀ i, d i ≤ S.s i) : P.Eliminates S M v z ζ d := by
  obtain ⟨t,ht,ht',hl,hr⟩ := hcut
  rcases le_total (A.offset S ζ) t with h|h
  · left
    apply LP.split ha S (by decide) (by decide) (by decide) hd ha.neg hf.skew ht h hl
      hf.t1 hf.t0 hf.t2
    intro l hc
    refine ⟨_,?_,hc.phi⟩
    intro h0 h2
    obtain ⟨a,b,c⟩ := A.length_big ha S hf (Or.inl ⟨h0,h2⟩)
    exact A.estimate ha S hf hc hz ((hc.upper 1).trans (hd 1)) a b c
  · right
    have hu : (S.s 2-S.s 0)/S.e - (-ζ)/(A.K*S.e) ≤ -t := by
      unfold offset at h
      rw [← neg_sub (S.s 0) (S.s 2),neg_div,neg_div]
      linarith
    have hg : (-A.pos)*S.e ≤ S.s 2-S.s 0 ∧ S.s 2-S.s 0 ≤ (-A.neg)*S.e := by
      constructor <;> linarith only [hf.skew.1,hf.skew.2]
    apply LP.split ha S (by decide) (by decide) (by decide) hd (by linarith only [ha.pos]) hg
      (by linarith only [ht']) hu hr hf.t1 hf.t2 hf.t0
    intro l hc
    refine ⟨-srPhi (l 0) (l 1) (l 2) z,?_,?_⟩
    · intro h2 h0
      obtain ⟨a,b,c⟩ := A.length_big ha S hf (Or.inr ⟨h2,h0⟩)
      rw [← neg_sub (l 0) (l 2)]
      exact (A.estimate ha S hf hc hz ((hc.upper 1).trans (hd 1)) a b c).reverse
    · rw [neg_sub_neg,abs_sub_comm]; exact hc.phi
end Angle

end MinPlus38
end
