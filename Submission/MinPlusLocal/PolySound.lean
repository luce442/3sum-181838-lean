import Submission.MinPlusLocal.Planes
import Submission.MinPlusLocal.PolyCheck
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

namespace Cert
abbrev Point := ℝ × ℝ × ℝ

def Plane.eval (a : Plane) (p : Point) : ℝ := a.x*p.1+a.y*p.2.1+a.u*p.2.2
def Feas (ps : List Plane) (p : Point) : Prop := ∀ a ∈ ps, (a.d:ℝ) ≤ a.eval p
def tight (p : Point) (a : Plane) : Prop := a.eval p = a.d

def wedge (a b : Plane) : Point :=
  ⟨(a.y:ℝ)*b.u-a.u*b.y, (a.u:ℝ)*b.x-a.x*b.u, (a.x:ℝ)*b.y-a.y*b.x⟩

theorem wedge_det (a b c : Plane) : a.eval (wedge b c) = (a.det b c : ℝ) := by
  unfold Plane.eval wedge Plane.det
  dsimp only; push_cast; ring

theorem wedge_zero (a b : Plane) (h : wedge a b = 0) (c : Plane) : a.det b c = 0 := by
  have H := wedge_det c a b
  rw [h] at H
  have he : c.det a b = 0 := by
    simp [Plane.eval] at H
    exact_mod_cast H.symm
  rw [← he]
  unfold Plane.det; ring

theorem flat_direction (act : Plane → Prop)
    (h : ∀ a b c, act a → act b → act c → a.det b c = 0) :
    ∃ v : Point, v ≠ 0 ∧ ∀ a, act a → a.eval v = 0 := by
  by_cases h2 : ∃ b c, act b ∧ act c ∧ wedge b c ≠ 0
  · obtain ⟨b,c,hb,hc,hn⟩ := h2
    exact ⟨_,hn,fun a ha => by rw [wedge_det,h a b c ha hb hc,Int.cast_zero]⟩
  push Not at h2
  by_cases h1 : ∃ b c, act b ∧ wedge b c ≠ 0
  · obtain ⟨b,c,hb,hn⟩ := h1
    exact ⟨_,hn,fun a ha => by rw [wedge_det,wedge_zero a b (h2 a b ha hb) c,Int.cast_zero]⟩
  push Not at h1
  refine ⟨(1,0,0),by simp,?_⟩
  intro a ha
  have H := congrArg (fun v : Point => v.2.2) (h1 a ⟨0,1,0,0⟩ ha)
  simpa [wedge,Plane.eval] using H

def shift (p v : Point) (t : ℝ) : Point :=
  (p.1+t*v.1,p.2.1+t*v.2.1,p.2.2+t*v.2.2)

theorem shift_eval (p v : Point) (a : Plane) (t : ℝ) :
    a.eval (shift p v t) = a.eval p + t*a.eval v := by
  unfold Plane.eval shift; dsimp; ring

theorem shift_feas (ps : List Plane) {p v : Point} (hf : Feas ps p)
    (hv : ∀ a, a ∈ ps ∧ tight p a → a.eval v = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Feas ps (shift p v t) ∧ Feas ps (shift p v (-t)) := by
  have he (a : Plane) (ha : a ∈ ps) :
      ∀ᶠ t in 𝓝 (0:ℝ), (a.d:ℝ) ≤ a.eval (shift p v t) ∧ (a.d:ℝ) ≤ a.eval (shift p v (-t)) := by
    rcases (hf a ha).eq_or_lt with h|h
    · filter_upwards with t
      rw [shift_eval,shift_eval,hv a ⟨ha,h.symm⟩,h]
      simp
    have h1 : Continuous (fun t : ℝ => a.eval p+t*a.eval v) := by fun_prop
    have h2 : Continuous (fun t : ℝ => a.eval p+(-t)*a.eval v) := by fun_prop
    have he1 := (h1.continuousAt (x := 0)).eventually (eventually_ge_nhds
      (show (a.d : ℝ) < a.eval p+0*a.eval v by simpa using h))
    have he2 := (h2.continuousAt (x := 0)).eventually (eventually_ge_nhds
      (show (a.d : ℝ) < a.eval p+(-0)*a.eval v by simpa using h))
    simpa only [shift_eval] using he1.and he2
  have hall := (Filter.eventually_all_finite (I := {a | a ∈ ps}) ps.finite_toSet).mpr he
  filter_upwards [hall] with t ht
  exact ⟨fun a ha => (ht a ha).1,fun a ha => (ht a ha).2⟩

def StrictMid (f : Point → ℝ) : Prop := ∀ (p v : Point) (t : ℝ), v ≠ 0 → 0 < t →
  f (shift p v t) + f (shift p v (-t)) < 2*f p

theorem extreme (ps : List Plane) (f : Point → ℝ) (hc : Continuous f)
    (hs : StrictMid f) (hb : ∀ p, Feas ps p → p ∈ Set.Icc ((0,0,0) : Point) (3,3,3))
    (he : ∀ p, Feas ps p → f p < 0 → ∀ a b c, (a ∈ ps ∧ tight p a) →
      (b ∈ ps ∧ tight p b) → (c ∈ ps ∧ tight p c) → a.det b c = 0) :
    ∀ x, Feas ps x → 0 ≤ f x := by
  intro x hx
  by_contra! hbad
  have hcl : IsClosed {p | Feas ps p} := by
    simp only [Feas,Set.ofPred_forall]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro _
    apply isClosed_le continuous_const
    unfold Plane.eval; fun_prop
  have hcc : IsCompact {p | Feas ps p} :=
    isCompact_Icc.of_isClosed_subset hcl (fun p hp => hb p hp)
  obtain ⟨p,hp,hmin⟩ := hcc.exists_isMinOn ⟨x,hx⟩ hc.continuousOn
  obtain ⟨v,hv,hv'⟩ := flat_direction _ (he p hp ((hmin hx).trans_lt hbad))
  obtain ⟨t,ht,h1,h2⟩ := (eventually_mem_nhdsWithin.and
    ((shift_feas ps hp hv').filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  have H1 : f p ≤ f (shift p v t) := hmin h1
  have H2 : f p ≤ f (shift p v (-t)) := hmin h2
  linarith only [hs p v t hv ht,H1,H2]
end Cert

namespace Cert

theorem meet_is (a b c : Plane) (p : Point) (ha : tight p a)
    (hb : tight p b) (hc : tight p c) :
    (↑(meet a b c).x : ℝ) = ↑(meet a b c).d*p.1 ∧
    (↑(meet a b c).y : ℝ) = ↑(meet a b c).d*p.2.1 ∧
    (↑(meet a b c).u : ℝ) = ↑(meet a b c).d*p.2.2 := by
  unfold meet
  dsimp only
  unfold Plane.det
  push_cast
  unfold tight at ha hb hc
  rw [← ha,← hb,← hc]
  unfold Plane.eval
  refine ⟨?_,?_,?_⟩ <;> ring

def AtPoint (w : Plane) (p : Point) : Prop :=
  w.d ≠ 0 ∧ (w.x:ℝ) = w.d*p.1 ∧ (w.y:ℝ) = w.d*p.2.1 ∧ (w.u:ℝ) = w.d*p.2.2

theorem AtPoint.inside {p : Point} {w : Plane} (h : AtPoint w p)
    (a : Plane) (ha : (a.d:ℝ) ≤ a.eval p) : contains w a = true := by
  rw [contains,decide_eq_true_eq]
  have e : (0:ℝ) ≤ w.d*(a.x*(w.x:ℝ)+a.y*w.y+a.u*w.u - a.d*w.d) := by
    rw [h.2.1,h.2.2.1,h.2.2.2]
    unfold Plane.eval at ha
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (w.d:ℝ))]
  exact_mod_cast e

theorem det_flip (a b c : Plane) : a.det c b = -a.det b c := by unfold Plane.det; ring
theorem det_swap (a b c : Plane) : b.det a c = -a.det b c := by unfold Plane.det; ring
theorem det_eq (a b : Plane) : a.det a b = 0 := by unfold Plane.det; ring
theorem det_eq' (a b : Plane) : a.det b b = 0 := by unfold Plane.det; ring

theorem no_pair {f : Plane → Plane → Bool} (l : List Plane)
    (a : Plane) (act : Plane → Prop) (h : check2 f l = true)
    (he : ∀ b ∈ l, ∀ c ∈ l, f b c = true → act b → act c → a.det b c = 0) :
    ∀ b ∈ l, ∀ c ∈ l, act b → act c → a.det b c = 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [check2,Bool.and_eq_true,List.all_eq_true] at h
    intro b hb c hc h1 h2
    rcases List.mem_cons.mp hb with rfl | hb0
    · rcases List.mem_cons.mp hc with rfl | hc0
      · exact det_eq' _ _
      · exact he _ (List.mem_cons_self) _ (List.mem_cons_of_mem _ hc0) (h.1 _ hc0) h1 h2
    · rcases List.mem_cons.mp hc with rfl | hc0
      · rw [det_flip,he _ List.mem_cons_self _ (List.mem_cons_of_mem _ hb0) (h.1 _ hb0) h2 h1,neg_zero]
      · exact ih h.2 (fun b hb c hc => he _ (List.mem_cons_of_mem _ hb) _
          (List.mem_cons_of_mem _ hc)) _ hb0 _ hc0 h1 h2

theorem no_triple {f : Plane → Plane → Plane → Bool} (l : List Plane)
    (act : Plane → Prop) (h : check3 f l = true)
    (he : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, f a b c = true → act a → act b → act c → a.det b c = 0) :
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, act a → act b → act c → a.det b c = 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [check3,Bool.and_eq_true] at h
    have lead (a b : Plane) (ha : a ∈ p::l) (hb : b ∈ p::l) (hp : act p)
        (ha' : act a) (hb' : act b) : p.det a b = 0 := by
      rcases List.mem_cons.mp ha with rfl|ha
      · exact det_eq _ _
      rcases List.mem_cons.mp hb with rfl|hb
      · rw [det_flip,det_eq,neg_zero]
      exact no_pair l p act h.1 (fun a ha b hb h0 =>
        he _ List.mem_cons_self _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)
          h0 hp) a ha b hb ha' hb'
    intro a ha b hb c hc h1 h2 h3
    rcases List.mem_cons.mp ha with rfl|ha'
    · exact lead _ _ hb hc h1 h2 h3
    rcases List.mem_cons.mp hb with rfl|hb'
    · rw [det_swap,lead _ _ ha hc h2 h1 h3,neg_zero]
    rcases List.mem_cons.mp hc with rfl|hc'
    · rw [det_flip,det_swap,lead _ _ ha hb h3 h1 h2,neg_zero,neg_zero]
    exact ih h.2 (fun a ha b hb c hc =>
      he _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb) _
        (List.mem_cons_of_mem _ hc)) _ ha' _ hb' _ hc' h1 h2 h3

theorem poly_sound {ps : List Plane} {test : Plane → Bool} (h : poly ps test = true)
    (f : Point → ℝ) (hc : Continuous f) (hs : StrictMid f)
    (hb : ∀ p, Feas ps p → p ∈ Set.Icc ((0,0,0) : Point) (3,3,3))
    (ht : ∀ w p, AtPoint w p → test w = true → 0 ≤ f p) :
    ∀ x, Feas ps x → 0 ≤ f x := by
  apply extreme ps f hc hs hb
  intro p hp hn a b c ha h1 h2
  apply no_triple ps (tight p) h _ a ha.1 b h1.1 c h2.1 ha.2 h1.2 h2.2
  intro a _ b _ c _ hu ha hb hc
  by_contra hz
  have he : AtPoint (meet a b c) p := ⟨hz,meet_is a b c p ha hb hc⟩
  have hall : ps.all (contains (meet a b c)) = true :=
    List.all_eq_true.mpr (fun r hr => he.inside r (hp r hr))
  have hh : (meet a b c).d ≠ 0 := hz
  simp [triple,hall,hh] at hu
  exact (not_le_of_gt hn) (ht _ _ he hu)
end Cert

namespace Cert

def Weights.real (W : Weights) : Row :=
  ⟨W.a,W.b,W.h,W.L,W.J⟩

def objective (W : Weights) (q : ℤ) (a b c : ℝ) (x : Point) : ℝ :=
  W.real.test q (N-q : ℤ) (shrink a x.1) (shrink b x.2.1) (shrink c x.2.2)

theorem obj_strict {W : Weights} (h : W.pos = true) {q : ℤ} (hq : 0 < q) (hq' : q < N)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictMid (objective W q a b c) := by
  rw [Weights.pos,decide_eq_true_eq] at h
  have hA : 0 < W.real.a := Int.cast_pos.mpr h.1
  have hB : 0 < W.real.b := Int.cast_pos.mpr h.2.1
  have hH : 0 < W.real.h := Int.cast_pos.mpr h.2.2
  have hp : 0 < (q : ℝ) := Int.cast_pos.mpr hq
  have hp' : 0 < ((N-q:ℤ):ℝ) := Int.cast_pos.mpr (sub_pos.mpr hq')
  intro x v t hv ht
  have he : 0 < (q:ℝ)*W.real.a*a*v.1^2 + ((N-q:ℤ):ℝ)*W.real.a*b*v.2.1^2 +
      ((q:ℝ)*W.real.b+((N-q:ℤ):ℝ)*W.real.h)*c*v.2.2^2 := by
    by_cases h1 : v.1 = 0
    · by_cases h2 : v.2.1 = 0
      · have h3 : v.2.2 ≠ 0 := by
          intro he
          exact hv (Prod.ext h1 (Prod.ext h2 he))
        positivity
      · positivity
    · positivity
  have heq : 2*objective W q a b c x - (objective W q a b c (shift x v t) +
      objective W q a b c (shift x v (-t))) =
      2*t^2*((q:ℝ)*W.real.a*a*v.1^2 + ((N-q:ℤ):ℝ)*W.real.a*b*v.2.1^2 +
        ((q:ℝ)*W.real.b+((N-q:ℤ):ℝ)*W.real.h)*c*v.2.2^2) := by
    unfold objective Row.test shift shrink
    dsimp only
    ring
  exact sub_pos.mp (heq.symm ▸ mul_pos (by positivity : 0 < 2*t^2) he)

theorem loss_bound {w lo hi d : ℤ} {x c : ℝ} (hw : (w:ℝ) = d*x)
    (hl : (lo:ℝ) ≤ (N:ℝ)*c) (hh : (N:ℝ)*c ≤ hi) :
    (loss w d lo hi:ℝ) ≤ (↑(N*d*d : ℤ):ℝ)*shrink c x := by
  have h1 : (↑(w*(d-w) : ℤ):ℝ) = (d:ℝ)^2*x*(1-x) := by push_cast; rw [hw]; ring
  unfold loss
  dsimp only
  split
  case isTrue h =>
    have hr : (↑(w*(d-w) : ℤ):ℝ) < 0 := Int.cast_lt_zero.mpr h
    have he := mul_le_mul_of_nonpos_right hh hr.le
    rw [h1] at he
    unfold shrink
    push_cast
    rw [hw]
    linarith only [he]
  case isFalse h =>
    have hr : 0 ≤ (↑(w*(d-w) : ℤ):ℝ) := Int.cast_nonneg (not_lt.mp h)
    have he := mul_le_mul_of_nonneg_right hl hr
    rw [h1] at he
    unfold shrink
    push_cast
    rw [hw]
    linarith only [he]

theorem mono_test {W : Weights} (h : W.pos = true) {q : ℤ}
    (hq : 0 < q) (hq' : q < N) {x y u X Y U : ℝ}
    (hx : x ≤ X) (hy : y ≤ Y) (hu : u ≤ U) :
    W.real.test q (N-q:ℤ) x y u ≤ W.real.test q (N-q:ℤ) X Y U := by
  rw [Weights.pos,decide_eq_true_eq] at h
  have hA : 0 ≤ W.real.a := Int.cast_nonneg h.1.le
  have hB : 0 ≤ W.real.b := Int.cast_nonneg h.2.1.le
  have hH : 0 ≤ W.real.h := Int.cast_nonneg h.2.2.le
  have hp : 0 ≤ (q : ℝ) := Int.cast_nonneg hq.le
  have hp' : 0 ≤ ((N-q:ℤ):ℝ) := Int.cast_nonneg (sub_nonneg.mpr hq'.le)
  unfold Row.test
  gcongr

theorem vertex_obj {G : RangeI} {q : ℤ} {a b c : ℝ} (hq : 0 < q) (hq' : q < N)
    (ha : G.lo ≤ (N:ℝ)*a ∧ (N:ℝ)*a ≤ G.hi)
    (hb : G.elo ≤ (N:ℝ)*b ∧ (N:ℝ)*b ≤ G.ehi)
    (hc : G.lo ≤ (N:ℝ)*c ∧ (N:ℝ)*c ≤ G.hi)
    {w : Plane} {p : Point} (hw : AtPoint w p) (W : Weights) (h : W.pos = true)
    (hg : W.good q (loss w.x w.d G.lo G.hi)
      (loss w.y w.d G.elo G.ehi) (loss w.u w.d G.lo G.hi) (N*w.d*w.d) = true) :
    0 ≤ objective W q a b c p := by
  let d := N*w.d*w.d
  let x := loss w.x w.d G.lo G.hi
  let y := loss w.y w.d G.elo G.ehi
  let u := loss w.u w.d G.lo G.hi
  have hd : 0 < (d:ℝ) := by
    have hn : 0 < N := by decide
    have hz : 0 < w.d*w.d := mul_self_pos.mpr hw.1
    exact Int.cast_pos.mpr (by unfold d; rw [mul_assoc]; exact mul_pos hn hz)
  have hx : (x:ℝ)/d ≤ shrink a p.1 :=
    (div_le_iff₀' hd).mpr (loss_bound hw.2.1 ha.1 ha.2)
  have hy : (y:ℝ)/d ≤ shrink b p.2.1 :=
    (div_le_iff₀' hd).mpr (loss_bound hw.2.2.1 hb.1 hb.2)
  have hu : (u:ℝ)/d ≤ shrink c p.2.2 :=
    (div_le_iff₀' hd).mpr (loss_bound hw.2.2.2 hc.1 hc.2)
  refine le_trans ?_ (mono_test h hq hq' hx hy hu)
  rw [Weights.good,decide_eq_true_eq] at hg
  have hi : (0:ℝ) ≤ (q:ℝ)*(W.a*(x:ℝ)+W.b*(u:ℝ)-W.L*(d:ℝ)) +
      ((N-q:ℤ):ℝ)*(W.a*(y:ℝ)+W.h*(u:ℝ)-W.J*(d:ℝ)) := by exact_mod_cast hg
  simp only [Weights.real,Row.test]
  field_simp
  linarith only [hi]
end Cert

namespace Cert

def RangeI.angle (g : RangeI) (A : Slope) : Angle :=
  ⟨g.big/(N:ℝ),g.eps/(N:ℝ),g.small/(N:ℝ),g.lo/(N:ℝ),g.hi/(N:ℝ),
   g.elo/(N:ℝ),g.ehi/(N:ℝ),g.neg/(N:ℝ),g.pos/(N:ℝ),
   A.σ/(N:ℝ),A.I/(N:ℝ),A.H/(N:ℝ),A.K/(N:ℝ),A.b/(N:ℝ)⟩

theorem Npos : 0 < (N:ℝ) := by norm_num [N]

theorem box_bound {lo hi : ℤ} (hh : hi ≤ N) (ps : List Plane)
    (x : Point) (h : Feas (box lo hi ++ ps) x) (hl : 0 ≤ lo) :
    x ∈ Set.Icc ((0,0,0) : Point) (3,3,3) := by
  have hs (a : Plane) (ha : a ∈ box lo hi) := h a (List.mem_append_left _ ha)
  have ha := hs ⟨1,0,0,0⟩ (by simp [box])
  have hb := hs ⟨-5,0,0,-12⟩ (by simp [box])
  have hc := hs ⟨0,1,0,0⟩ (by simp [box])
  have hd := hs ⟨0,-1,0,-2⟩ (by simp [box])
  have he := hs ⟨0,0,N,lo⟩ (by simp [box])
  have hf := hs ⟨0,0,-N,-hi⟩ (by simp [box])
  norm_num [Plane.eval] at ha hb hc hd he hf
  have h0 : (0:ℝ) ≤ lo := Int.cast_nonneg hl
  have h1 : (hi:ℝ) ≤ N := by exact_mod_cast hh
  refine ⟨⟨ha,hc,?_⟩,⟨?_,?_,?_⟩⟩
  · exact nonneg_of_mul_nonneg_right (le_trans h0 he) Npos
  · change x.1 ≤ 3; linarith only [hb]
  · change x.2.1 ≤ 3; linarith only [hd]
  · change x.2.2 ≤ 3
    apply (mul_le_mul_iff_right₀ Npos).mp
    linarith only [h1,hf,Npos]

theorem box_feas {lo hi : ℤ} (x y u : ℝ) (hlo : (lo:ℝ) ≤ N*u) (hhi : (N:ℝ)*u ≤ hi)
    (h0 : 0 ≤ x) (h1 : x ≤ 2.4) (h2 : 0 ≤ y) (h3 : y ≤ 2) (h4 : 1 ≤ x+y+u) :
    Feas (box lo hi) (x,y,u) := by
  unfold Feas
  simp only [box,List.forall_mem_cons,List.not_mem_nil]
  norm_num [Plane.eval]
  all_goals repeat' first | constructor | linarith only [h0,h1,h2,h3,h4,hlo,hhi]

theorem in_poly {G : RangeI} {A : Slope} {l h t lo hi : ℤ} {x y u : ℝ}
    (hlo : (lo:ℝ) ≤ N*u) (hhi : (N:ℝ)*u ≤ hi)
    (H : (G.angle A).Planes (l/(N:ℝ)) (h/(N:ℝ)) (t/(N:ℝ)) x y u) :
    Feas (upper A l h t lo hi) (x,y,u) ∨ Feas (lower A h t lo hi) (x,y,u) := by
  obtain ⟨ha,hb,hc,hd,_,_,hs,ht⟩ := H
  have hbox := box_feas x y u hlo hhi ha hb hc hd hs
  simp only [RangeI.angle] at ht
  rcases ht with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
  · left
    intro a hmem
    rcases List.mem_append.mp hmem with hmem|hmem
    · exact hbox _ hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    have hN := Npos
    rcases hmem with rfl|rfl|rfl
    · norm_num [Plane.eval]
      linarith only [(div_le_iff₀ hN).mp h1]
    · norm_num [Plane.eval]
      field_simp at h2
      linarith only [h2]
    · norm_num [Plane.eval]
      field_simp at h3
      linarith only [h3]
  · right
    intro a hmem
    rcases List.mem_append.mp hmem with hmem|hmem
    · exact hbox _ hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    have hN := Npos
    rcases hmem with rfl|rfl
    · norm_num [Plane.eval]
      linarith only [(le_div_iff₀ hN).mp h1]
    · norm_num [Plane.eval]
      field_simp at h2
      linarith only [h2]

theorem passing_row {G : RangeI} {W V R : Weights} {q : ℤ}
    {a b c : ℝ} (hq : 0 < q) (hq' : q < N)
    (ha : G.lo ≤ (N:ℝ)*a ∧ (N:ℝ)*a ≤ G.hi)
    (hb : G.elo ≤ (N:ℝ)*b ∧ (N:ℝ)*b ≤ G.ehi)
    (hc : G.lo ≤ (N:ℝ)*c ∧ (N:ℝ)*c ≤ G.hi)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    {p : Point} {X Y U : ℝ} (hx : shrink a p.1 ≤ X) (hy : shrink b p.2.1 ≤ Y)
    (hu : shrink c p.2.2 ≤ U)
    {ps : List Plane} (hps : ∀ s, Feas ps s → s ∈ Set.Icc ((0,0,0) : Point) (3,3,3))
    (hp : Feas ps p) (hpoly : poly ps (vert G W V R q) = true)
    (W' : Weights) (h' : W'.pos = true) (hw : W' = W ∨ W' = V ∨ W' = R) :
    0 ≤ W'.real.test q (N-q:ℤ) X Y U := by
  refine le_trans ?_ (mono_test h' hq hq' hx hy hu)
  apply poly_sound hpoly (objective W' q a b c) _ (obj_strict h' hq hq' ha0 hb0 hc0) hps _ p hp
  · unfold objective Row.test shrink; fun_prop
  · intro w s hs ht
    simp only [vert,Bool.and_eq_true] at ht
    apply vertex_obj hq hq' ha hb hc hs W' h'
    rcases hw with rfl|rfl|rfl
    · exact ht.1.1
    · exact ht.1.2
    · exact ht.2
end Cert

end MinPlus38
end
