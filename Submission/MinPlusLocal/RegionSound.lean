import Submission.MinPlusLocal.PolySound
import Submission.MinPlusLocal.DataRegion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

namespace Cert

theorem range_valid (g : RangeI) (A : Slope) (hg : g.valid = true) (ha : A.valid g = true) :
    (g.angle A).Valid := by
  rw [RangeI.valid,decide_eq_true_eq] at hg
  unfold Slope.valid at ha
  dsimp only at ha
  rw [decide_eq_true_eq] at ha
  obtain ⟨u1,u2,u3,u4,u5,u6,u7,u8,u9,u10⟩ := hg
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12⟩ := ha
  have hN := Npos
  constructor
  all_goals simp only [RangeI.angle,Angle.L,Angle.G,Angle.Q]
  · have hh := (Int.cast_lt (R := ℝ)).mpr u1
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr u2
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr u3
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr u4
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr u5
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr u6
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr u7
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr u8
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr u9
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr u10
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr v1
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v2
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr v3
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr v4
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v5
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr v7
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_lt (R := ℝ)).mpr v8
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v9
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v10
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v6
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v11
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr v12
    push_cast at hh
    field_simp
    linarith only [hh]

def Patch.real (p : Patch) : Profile :=
  ⟨p.D/(N:ℝ),p.c/(N:ℝ),⟨p.a/(N:ℝ),p.b/(N:ℝ),p.f/(N:ℝ)⟩,p.l/(N:ℝ),p.r/(N:ℝ),
    p.kl/(N:ℝ),p.kr/(N:ℝ)⟩

def MatrixI.real (m : MatrixI) : Mat :=
  ⟨m.a/(M:ℝ),m.b/(M:ℝ),m.f/(M:ℝ)⟩

theorem M_eq : (M:ℝ) = (N:ℝ)^5 := by unfold M; push_cast; ring
theorem Mpos : 0 < (M:ℝ) := M_eq.symm ▸ pow_pos Npos 5

theorem real_mat (P : Patch) (i j : Bool) : (P.mat i j).real = P.real.matrix i j := by
  have hn := Npos
  cases i <;> cases j <;>
    simp only [MatrixI.real,Patch.mat,Patch.real,Profile.matrix,Profile.ml,Profile.mr,
      Mat.plus,Mat.rankOne,Bool.false_eq_true,if_false,if_true,Mat.mk.injEq]
  all_goals push_cast
  all_goals rw [M_eq]
  all_goals refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem Patch.dom_real (P : Patch) {x y : ℤ} (hy : 0 < y) (ha : N < P.a) (h : P.dom x y = true) :
    P.real.core.Dominates (x/(y:ℝ)) := by
  rw [Patch.dom,decide_eq_true_eq] at h
  have he := (Int.cast_le (R := ℝ)).mpr h
  push_cast at he
  have hn := Npos
  have hp : 0 < (y:ℝ) := Int.cast_pos.mpr hy
  refine ⟨(one_lt_div hn).mpr (Int.cast_lt.mpr ha),?_⟩
  simp only [Patch.real]
  field_simp
  linarith only [he]

theorem patch_valid (P : Patch) (h : P.valid = true) :
    P.real.Valid ∧ P.real.Aligned := by
  simp only [Patch.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d,c1,c2,l,r,kl,kr,a,L,R⟩,h0⟩,hl⟩,hr⟩ := h
  have h1 : 0 < N+P.c := by linarith
  have h2 : 0 < N-P.c := by linarith
  have H0 := P.dom_real (by decide : (0:ℤ)<1) a h0
  have HL := P.dom_real h1 a hl
  have HR := P.dom_real h2 a hr
  have hn := Npos
  have hcl : (-(N:ℝ)) < P.c := by exact_mod_cast c1
  have hcr : (P.c:ℝ) < N := by exact_mod_cast c2
  have hl' : 0 < (N:ℝ)+P.c := by linarith
  have hr' : 0 < (N:ℝ)-P.c := by linarith
  constructor
  · refine ⟨div_pos (Int.cast_pos.mpr d) hn,?_,?_,div_pos (Int.cast_pos.mpr l) hn,
      div_pos (Int.cast_pos.mpr r) hn,div_nonneg (Int.cast_nonneg kl) hn.le,
      div_nonneg (Int.cast_nonneg kr) hn.le,?_,?_,?_⟩
    · simp only [Patch.real]; field_simp; linarith
    · simp only [Patch.real]; field_simp; linarith
    · simpa using H0
    · rw [show -P.real.D/(1+P.real.c) = ((-P.D:ℤ):ℝ)/((N+P.c:ℤ):ℝ) by
        simp only [Patch.real]; push_cast; field_simp]
      exact HL
    · rw [show P.real.D/(1-P.real.c) = (P.D:ℝ)/((N-P.c:ℤ):ℝ) by
        simp only [Patch.real]; push_cast; field_simp]
      exact HR
  · unfold Profile.Aligned
    simp only [Patch.real]
    have hlc := (Int.cast_le (R := ℝ)).mpr L
    have hrc := (Int.cast_le (R := ℝ)).mpr R
    push_cast at hlc hrc
    constructor <;> field_simp <;> linarith only [hlc,hrc]
end Cert

namespace Cert
theorem corner_test (P : Patch) (m : MatrixI) (s v : ℤ)
    (A B x y u : ℝ) :
    (P.corner m s v).real.test A B x y u =
    (N:ℝ)^3*(M:ℝ)^2*(P.real.corner m.real s (v/(N:ℝ))).test A B x y u := by
  have hn := Npos
  have hm := Mpos
  simp only [Patch.corner,Weights.real,Row.test,Profile.corner,Patch.real,MatrixI.real,Mat.det]
  push_cast
  field_simp

theorem ray_test (P : Patch) (s : ℤ) (A B x y u : ℝ) :
    (P.ray s).real.test A B x y u = (N:ℝ)*(P.real.ray s).test A B x y u := by
  have hn := Npos
  simp only [Patch.ray,Weights.real,Row.test,Profile.ray,Patch.real]
  push_cast
  field_simp
  ring

theorem affine_nonneg (P : Profile) (m : Mat) (s v v0 v1 A B x y u : ℝ)
    (hl : v0 ≤ v) (hr : v ≤ v1)
    (h0 : 0 ≤ (P.corner m s v0).test A B x y u)
    (h1 : 0 ≤ (P.corner m s v1).test A B x y u) :
    0 ≤ (P.corner m s v).test A B x y u := by
  rcases hl.eq_or_lt with H|H
  · rwa [← H]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (H.trans_le hr))
  have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr hr) h0)
    (mul_nonneg (sub_nonneg.mpr hl) h1)
  apply hh.trans_eq
  simp only [Profile.corner, Row.test]
  ring

def Tests (W V R : Weights) (q : ℤ) (X Y U : ℝ) : Prop :=
  0 ≤ W.real.test q (N-q:ℤ) X Y U ∧
  0 ≤ V.real.test q (N-q:ℤ) X Y U ∧
  0 ≤ R.real.test q (N-q:ℤ) X Y U

theorem scaled_test {P : Patch} {m : MatrixI} {s x y q : ℤ} {X Y U : ℝ}
    (v : ℝ) (h0 : x/(N:ℝ) ≤ v) (h1 : v ≤ y/(N:ℝ))
    (h : Tests (P.corner m s x) (P.corner m s y) (P.ray s) q X Y U) :
    0 ≤ (P.real.corner m.real s v).test q (N-q:ℤ) X Y U ∧
    0 ≤ (P.real.ray s).test q (N-q:ℤ) X Y U := by
  unfold Tests at h
  rw [corner_test,corner_test,ray_test] at h
  have hn := Npos
  have hm := Mpos
  have hw : 0 < (N:ℝ)^3*(M:ℝ)^2 := by positivity
  exact ⟨affine_nonneg _ _ _ _ _ _ _ _ _ _ _ h0 h1
    (nonneg_of_mul_nonneg_right h.1 hw) (nonneg_of_mul_nonneg_right h.2.1 hw),
    nonneg_of_mul_nonneg_right h.2.2 hn⟩

theorem one_bin (G : RangeI) (A : Slope) (l h t lo hi : ℤ) (W V R : Weights)
    (q : ℤ) (hq : 0 < q) (hq' : q < N)
    (hp : W.pos = true) (hv : V.pos = true) (hr : R.pos = true)
    (hl : 0 ≤ lo) (hh : hi ≤ N)
    (hup : poly (upper A l h t lo hi) (vert G W V R q) = true)
    (hdn : poly (lower A h t lo hi) (vert G W V R q) = true)
    (hg : G.valid = true)
    (x y u : ℝ) (hlo : (lo:ℝ) ≤ N*u) (hhi : (N:ℝ)*u ≤ hi)
    (H : (G.angle A).Planes (l/(N:ℝ)) (h/(N:ℝ)) (t/(N:ℝ)) x y u)
    (a b c : ℝ) (ha0 : G.lo/(N:ℝ) ≤ a) (ha1 : a ≤ G.hi/(N:ℝ))
    (hb0 : G.elo/(N:ℝ) ≤ b) (hb1 : b ≤ G.ehi/(N:ℝ))
    (hc0 : G.lo/(N:ℝ) ≤ c) (hc1 : c ≤ G.hi/(N:ℝ))
    (X Y U : ℝ) (hx : shrink a x ≤ X) (hy : shrink b y ≤ Y) (hu : shrink c u ≤ U) :
    Tests W V R q X Y U := by
  rw [RangeI.valid,decide_eq_true_eq] at hg
  have hh1 : 0 < G.lo := hg.2.2.1
  have hh2 : 0 < G.elo := hg.2.2.2.2.2.1
  have ha := And.intro ((div_le_iff₀' Npos).mp ha0) ((le_div_iff₀' Npos).mp ha1)
  have hb := And.intro ((div_le_iff₀' Npos).mp hb0) ((le_div_iff₀' Npos).mp hb1)
  have hc := And.intro ((div_le_iff₀' Npos).mp hc0) ((le_div_iff₀' Npos).mp hc1)
  have h1 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hh1) Npos) ha0
  have h2 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hh2) Npos) hb0
  have h3 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hh1) Npos) hc0
  have aux (ps : List Plane)
      (he : Feas (box lo hi ++ ps) (x,y,u))
      (ht : poly (box lo hi ++ ps) (vert G W V R q) = true) :
      Tests W V R q X Y U := by
    have hp' := passing_row (G := G) (p := (x,y,u)) hq hq' ha hb hc h1 h2 h3 hx hy hu
      (fun x h => box_bound hh ps x h hl) he ht
    exact ⟨hp' W hp (Or.inl rfl),hp' V hv (Or.inr (Or.inl rfl)),hp' R hr (Or.inr (Or.inr rfl))⟩
  rcases in_poly hlo hhi H with h|h
  · exact aux _ h hup
  · exact aux _ h hdn
end Cert

namespace Cert

theorem end_le {G : RangeI} {A : Slope} {l h t : ℤ} {W V R : Weights}
    (bs : List Bin) {u : ℤ} (he : bins G A l h t W V R u bs = true) : u ≤ N := by
  induction bs generalizing u with
  | nil =>
    simp only [bins,beq_iff_eq] at he
    exact he.le
  | cons b bs ih =>
    simp only [bins,Bool.and_eq_true,decide_eq_true_eq] at he
    exact he.1.1.1.1.trans (ih he.2)

theorem pick_bin {G : RangeI} {A : Slope} {l h t : ℤ} {W V R : Weights}
    (bs : List Bin) {u : ℤ} (hb : bins G A l h t W V R u bs = true)
    (hn : 0 ≤ u) {r : ℝ} (hr : (u:ℝ) ≤ r) (hr' : r ≤ N) (hne : bs ≠ []) :
    ∃ lo hi q : ℤ, 0 ≤ lo ∧ hi ≤ N ∧ (lo:ℝ) ≤ r ∧ r ≤ hi ∧
      0 < q ∧ q < N ∧ poly (upper A l h t lo hi) (vert G W V R q) = true ∧
      poly (lower A h t lo hi) (vert G W V R q) = true := by
  induction bs generalizing u with
  | nil => contradiction
  | cons b bs ih =>
    simp only [bins,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨hl,ha,ha'⟩,hp⟩,hq⟩,he⟩ := hb
    rcases le_or_gt r (b.stop:ℝ) with hrr|hrr
    · exact ⟨u,b.stop,b.q,hn,end_le bs he,hr,hrr,ha,ha',hp,hq⟩
    apply ih he (hn.trans hl) hrr.le
    intro heq
    rw [heq,bins,beq_iff_eq] at he
    rw [he] at hrr
    exact not_le_of_gt hrr hr'

theorem pair_sound {G : RangeI} {A : Slope} {P : Patch} {m : MatrixI}
    {s t x y l h : ℤ} {bs : List Bin} (hg : G.valid = true)
    (he : pair G A P m s t x y l h bs = true)
    {v : ℝ} (hl : x/(N:ℝ) ≤ v) (hh : v ≤ y/(N:ℝ)) :
    (G.angle A).LP (l/(N:ℝ)) (h/(N:ℝ)) (t/(N:ℝ))
      (P.real.corner m.real s v) (P.real.ray s) := by
  simp only [pair,Bool.and_eq_true] at he
  obtain ⟨⟨⟨hw,hv⟩,hr⟩,hb⟩ := he
  intro u hu hu'
  have h0 : ((0:ℤ):ℝ) ≤ (N:ℝ)*u := by simpa using (mul_nonneg Npos.le hu)
  have h1 := mul_le_of_le_one_right Npos.le hu'
  have hne : bs ≠ [] := by
    intro heq
    rw [heq,bins] at hb
    norm_num [N] at hb
  obtain ⟨lo,hi,q,hlo,hhi,hlo',hhi',hq,hq',hup,hdn⟩ :=
    pick_bin bs hb le_rfl h0 h1 hne
  refine ⟨q,(N-q:ℤ),Int.cast_pos.mpr hq,Int.cast_pos.mpr (sub_pos.mpr hq'),?_⟩
  intro r p hp a b c ha0 ha1 hb0 hb1 hc0 hc1 X Y U hX hY hU
  exact scaled_test v hl hh (one_bin G A l h t lo hi _ _ _ q hq hq' hw hv hr hlo hhi
    hup hdn hg r p u hlo' hhi' hp a b c ha0 ha1 hb0 hb1 hc0 hc1 X Y U hX hY hU)

theorem slices_sound {G : RangeI} {A : Slope} {P : Patch} {m : MatrixI}
    {e x : ℤ} (bs : List Slice) (hg : G.valid = true)
    (he : slices G A P m e x bs = true)
    {v : ℝ} (hl : x/(N:ℝ) ≤ v) (hh : v ≤ e/(N:ℝ)) (hne : bs ≠ []) :
    (G.angle A).Cut P.real m.real v := by
  induction bs generalizing x with
  | nil => contradiction
  | cons b bs ih =>
    simp only [slices,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨_,ht0,ht1⟩,hp⟩,hq⟩,hend⟩ := he
    rcases le_or_gt v (b.stop/(N:ℝ)) with h|h
    · have h1 := pair_sound hg hp hl h
      have h2 := pair_sound hg hq hl h
      refine ⟨b.t/(N:ℝ),?_,?_,?_,?_⟩
      · apply (le_div_iff₀ Npos).mpr; rw [neg_one_mul]; exact_mod_cast ht0
      · exact (div_le_one Npos).mpr (Int.cast_le.mpr ht1)
      · simpa only [RangeI.angle,Int.cast_one] using h1
      · simpa only [RangeI.angle,Int.cast_neg,Int.cast_one,neg_div] using h2
    apply ih hend h.le
    intro hbs
    rw [hbs,slices,decide_eq_true_eq] at hend
    exact (not_le_of_gt h) (hh.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hend) Npos.le))
end Cert

namespace Cert

def Slab.full (s : Slab) : Bool := decide (s.hi < s.lo) || !s.body.isEmpty

def Region.full (r : Region) : Bool :=
  r.mid.full && r.left.full && r.right.full && r.both.full

theorem Slab.bounds_real (S : Slab) (P : Patch) {i j : Bool} (h : S.bounds P i j = true)
    (hp : P.valid = true) {v : ℝ} (hw : P.real.Window i j v) :
    S.lo/(N:ℝ) ≤ v ∧ v ≤ S.hi/(N:ℝ) := by
  simp only [bounds,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  have hv := (patch_valid P hp).1
  have hN := Npos
  constructor
  · rcases h.1 with (hh|⟨hi,hh⟩)|⟨hj,hh⟩
    · apply (mul_le_mul_iff_right₀ hv.low).mp
      refine le_trans ?_ hw.1
      have ht := (Int.cast_le (R := ℝ)).mpr hh
      push_cast at ht
      simp only [Patch.real]
      field_simp
      linarith only [ht]
    · subst i
      apply le_trans _ (show -P.real.l ≤ v from hw.2.2.1)
      simp only [Patch.real,← neg_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) hN.le
    · subst j
      apply le_trans _ (show P.real.r ≤ v from hw.2.2.2)
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr hh) hN.le
  · rcases h.2 with (hh|⟨hi,hh⟩)|⟨hj,hh⟩
    · apply (mul_le_mul_iff_right₀ hv.high).mp
      refine hw.2.1.trans ?_
      have ht := (Int.cast_le (R := ℝ)).mpr hh
      push_cast at ht
      simp only [Patch.real]
      field_simp
      linarith only [ht]
    · subst i
      apply le_trans (show v ≤ -P.real.l from hw.2.2.1)
      simp only [Patch.real,← neg_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) hN.le
    · subst j
      apply le_trans (show v ≤ P.real.r from hw.2.2.2)
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr hh) hN.le

theorem Region.slab_pass (r : Region) (hp : r.pass = true) (hf : r.full = true)
    (i j : Bool) :
    (r.slab i j).pass r.g r.p i j = true ∧ (r.slab i j).full = true := by
  simp only [pass,Bool.and_eq_true] at hp
  simp only [full,Bool.and_eq_true] at hf
  cases i <;> cases j
  · exact ⟨hp.1.1.1.2,hf.1.1.1⟩
  · exact ⟨hp.1.2,hf.1.2⟩
  · exact ⟨hp.1.1.2,hf.1.1.2⟩
  · exact ⟨hp.2,hf.2⟩

theorem Region.ready (r : Region) (hp : r.pass = true) (hf : r.full = true)
    (S : Shape) (hb : (r.g.angle r.mid.ang).Fits S)
    (hcurv : ∀ i j, r.p.real.Curvature S (r.p.real.matrix i j)
      (r.g.angle (r.slab i j).ang).σ) :
    r.p.real.Ready S := by
  have hg : r.g.valid = true ∧ r.p.valid = true := by
    simp only [Region.pass,Bool.and_eq_true] at hp
    exact hp.1.1.1.1
  obtain ⟨hv,hal⟩ := patch_valid _ hg.2
  refine ⟨hv,hal,fun i j => ?_⟩
  obtain ⟨hs,hsf⟩ := r.slab_pass hp hf i j
  let s := r.slab i j
  have fit : (r.g.angle s.ang).Fits S :=
    ⟨hb.eps,hb.small,hb.big0,hb.big2,hb.t0,hb.t2,hb.t1,hb.skew⟩
  simp only [Slab.pass,Slab.basic,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨ha,hdet⟩,hbd⟩,hxs⟩ := hs
  have ha' := range_valid r.g s.ang hg.1 ha
  refine ⟨?_,_,ha'.sp,hcurv i j,?_⟩
  · rw [← real_mat]
    have hh := (Int.cast_lt (R := ℝ)).mpr hdet
    push_cast at hh
    have hm := Mpos
    simp only [MatrixI.real,Mat.det]
    field_simp
    linarith only [hh]
  · intro v z ζ d hw hz _ hd
    obtain ⟨h0,h1⟩ := s.bounds_real _ hbd hg.2 hw
    have hne : s.body ≠ [] := by
      intro he
      change s.full = true at hsf
      simp only [Slab.full,he,List.isEmpty_nil,Bool.not_true,Bool.or_false,decide_eq_true_eq] at hsf
      exact not_lt_of_ge ((div_le_div_iff_of_pos_right Npos).mp (h0.trans h1))
        (Int.cast_lt.mpr hsf)
    have H := slices_sound s.body hg.1 hxs h0 h1 hne
    rw [real_mat] at H
    exact Angle.eliminate _ ha' S fit _ _ _ _ _ _ H hz hd
end Cert

theorem Cert.data_full (n : ℕ) : (Cert.region n).full = true := by
  unfold Cert.region
  split <;> decide +kernel

#print axioms MinPlus38.Cert.Region.ready
#print axioms MinPlus38.Cert.data_full

end MinPlus38
end
