import Submission.MinPlusLocal.Contact
import Submission.Egret.ModZtTri

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- Side lengths in the order A,C,B, with the excess over perimeter 2. -/
structure Shape where
  s : Vec
  e : ℝ
  excess : e = s 0 + s 1 + s 2 - 2
  pos : 0 < e
  info : ∀ i, 0 < s i ∧ s i < 1 ∧ 0 < 2*s i - e

namespace Shape
variable (S : Shape)

def t (i : Fin 3) : ℝ := 2*S.s i - S.e
def G : ℝ := S.e * S.t 0 * S.t 1 * S.t 2
def c (m : Vec) : Vec := fun i => m i / S.t i
def b (m : Vec) : ℝ := (S.c m 0 + S.c m 2 - S.c m 1)/2

theorem tp (i : Fin 3) : 0 < S.t i := (S.info i).2.2
theorem gp : 0 < S.G := mul_pos (mul_pos (mul_pos S.pos (S.tp 0)) (S.tp 1)) (S.tp 2)
theorem cp {m : Vec} (hp : ∀ i, 0 < m i) (i : Fin 3) : 0 < S.c m i := div_pos (hp i) (S.tp i)
theorem cm (m : Vec) (i : Fin 3) : S.c m i * S.t i = m i :=
  div_mul_cancel₀ _ (S.tp i).ne'

def flat (m : Vec) : ℝ :=
  m 0*m 1*S.s 2^2 + m 1*m 2*S.s 0^2 + m 0*m 2*(S.s 1-S.e)^2

def V (m : Vec) : ℝ := S.flat m + S.G * S.b m ^ 2

theorem contV : Continuous S.V := by
  unfold V b c flat
  fun_prop

theorem flat_eq (m : Vec) :
    S.flat m = m 0*m 1*S.s 2^2 + m 1*m 2*S.s 0^2 + m 0*m 2*S.s 1^2 -
      S.G*S.c m 0*S.c m 2 := by
  have hf : S.G*S.c m 0*S.c m 2 = S.e*S.t 1*m 0*m 2 := by
    unfold G
    calc
      _ = S.e*S.t 1*(S.c m 0*S.t 0)*(S.c m 2*S.t 2) := by ring
      _ = _ := by rw [S.cm,S.cm]
  rw [hf]
  unfold flat t; ring

theorem V_formula (m : Vec) :
    S.V m = m 0*m 1*S.s 2^2 + m 1*m 2*S.s 0^2 + m 2*m 0*S.s 1^2 -
      S.e * (S.t 0*S.t 1*S.t 2*((S.c m 0+S.c m 1+S.c m 2)^2 -
        2*(S.c m 0^2+S.c m 1^2+S.c m 2^2))/4) := by
  rw [V,flat_eq]
  unfold G b; ring

def ofZ (z : Vec) (hz : ∀ i, 0 < z i) : Shape :=
  let s : Vec := ![fs (z 0) (z 1) (z 2) (z 0), fs (z 0) (z 1) (z 2) (z 1),
    fs (z 0) (z 1) (z 2) (z 2)]
  let hs := sr_simplex_facts (z 0) (z 1) (z 2) (hz 0) (hz 1) (hz 2)
  ⟨s,s 0+s 1+s 2-2,rfl,hs.1,hs.2⟩

theorem ofZ_side (z : Vec) (hz : ∀ i, 0 < z i) (i : Fin 3) :
    (ofZ z hz).s i = fs (z 0) (z 1) (z 2) (z i) := by fin_cases i <;> rfl

theorem ofZ_V (z : Vec) (hz : ∀ i, 0 < z i) (m : Vec) :
    (ofZ z hz).V m = fV (z 0) (z 1) (z 2) (m 0) (m 1) (m 2) := by
  rw [V_formula]
  rfl
end Shape

/-- A fixed upper configuration and the uncorrected variance estimate on
the *closed* mass simplex. -/
structure Scene (Z : ZhouPlacement) (S : Shape) : Prop where
  upper : ∀ i, sides (zbSites Z) i ≤ S.s i
  base : ∀ m ∈ simplex3, var3 (zbSites Z) m ≤ S.V m

theorem var_closure {X : Type*} [MetricSpace X] (u : Fin 3 → X)
    (V : Vec → ℝ) (hc : Continuous V)
    (hv : ∀ m ∈ simplex3, (∀ i, 0 < m i) → var3 u m ≤ V m) :
    ∀ m ∈ simplex3, var3 u m ≤ V m := by
  intro m hm
  let p (t : ℝ) : Vec := fun i => (1-t)*m i+t/3
  have hp : Continuous p := by unfold p; fun_prop
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hU : Tendsto (fun t => V (p t)) (𝓝[>] (0:ℝ)) (𝓝 (V m)) := by
    have h0 : p 0 = m := by ext i; simp [p]
    simpa only [Function.comp_def, h0] using ((hc.comp hp).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hF : Tendsto (fun t : ℝ => (1-t)*var3 u m) (𝓝[>] 0) (𝓝 (var3 u m)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (var3 u m)
  apply le_of_tendsto_of_tendsto hF hU
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_lt_nhds
    (show (0:ℝ)<1 from zero_lt_one))] with t ht0 ht1
  change 0 < t at ht0
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  have hpos (i : Fin 3) : 0 < p t i :=
    add_pos_of_nonneg_of_pos (mul_nonneg h1.le (hm.1 i)) (by positivity)
  have hs : p t ∈ simplex3 := by
    refine ⟨fun i => (hpos i).le,?_⟩
    simp only [p,Finset.sum_add_distrib,← Finset.mul_sum,hm.2,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  have : Nonempty X := ⟨u 0⟩
  refine le_trans (b := var3 u (p t)) (le_ciInf ?_) (hv (p t) hs hpos)
  intro x
  apply le_trans (mul_le_mul_of_nonneg_left (var3_le u hm.1 x) h1.le)
  unfold energy wt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ t/3))
    (sq_nonneg _)

theorem scene_ofZ (Z : ZhouPlacement) (z : Vec) (hz : ∀ i, 0 < z i)
    (hs : ∀ i, sides (zbSites Z) i ≤ (Shape.ofZ z hz).s i) :
    Scene Z (Shape.ofZ z hz) := by
  refine ⟨hs,var_closure _ _ (Shape.contV _) ?_⟩
  intro m hm hp
  have H := zbChordExists_of_B1 (zbChordB1_of_sector (zbSectorChord_of_tri zbChordTri_done))
  obtain ⟨o,d,h0,h1,h2,hch⟩ := H Z m hp hm.2
  have hd (i : Fin 3) : d i ≤ fs (z 0) (z 1) (z 2) (z i) := by
    rw [← Shape.ofZ_side z hz i]
    apply le_trans _ (hs i)
    fin_cases i
    · exact h0.trans_eq (dist_comm _ _)
    · exact h1
    · exact h2
  rw [Shape.ofZ_V]
  apply le_trans (var3_le _ hm.1 o)
  have hg := zbVarianceAlg_done z m _ d hz hp hm.2 hch hd
  unfold energy wt
  rw [Fin.sum_univ_three]
  exact hg

end MinPlus38
end
