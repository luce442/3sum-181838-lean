import Submission.MinPlusLocal.Projection
import Submission.Egret.ModSr2CapSound2Split
import Submission.Egret.ModSr2Hemi

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- First variation with a compensating squared distance. -/
theorem log_variation {X : Type*} [MetricSpace X] (h : CATZero X)
    (p o : X) (v : Fin 3 → X) (m : Vec) (hs : ∑ i, m i = 1)
    (hmin : ∀ y, energy v m p - dist p o ^ 2 ≤ energy v m y - dist y o ^ 2)
    (z : X) :
    ∑ i, m i * h.tangentPairing p z (v i) ≤ h.tangentPairing p z o := by
  have hlim := tendsto_finsetSum Finset.univ
    (fun i _ => (CATZero.radialPairing_endpoint_tendsto h p z (v i)).const_mul (m i))
  apply le_of_tendsto_of_tendsto hlim (CATZero.radialPairing_endpoint_tendsto h p z o)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht0 ht1
  change 0 < t at ht0
  let a := t^2
  have ha : 0 < a := sq_pos_of_pos ht0
  have he (x : X) : dist (h.segment p z a) x ^ 2 =
      a ^ 2 * dist p z ^ 2 + dist p x ^ 2 - 2 * a * h.radialPairing p z x a 1 := by
    dsimp [CATZero.radialPairing]
    rw [(CATZero.segment_spec h p x).2.1]
    field_simp
    ring
  have H := hmin (h.segment p z a)
  have hE : energy v m (h.segment p z a) =
      a^2*dist p z^2 + energy v m p - 2*a*(∑ i, m i*h.radialPairing p z (v i) a 1) := by
    unfold energy wt radii
    simp_rw [he]
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs, one_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hE, he o] at H
  apply (mul_le_mul_iff_right₀ ha).mp
  change a*(∑ i, m i*h.radialPairing p z (v i) a 1) ≤ a*h.radialPairing p z o a 1
  linarith only [H]

theorem log_variation_cone {X : Type*} [MetricSpace X] (h : CATZero X)
    (p o : X) (v : Fin 3 → X) (m : Vec) (hs : ∑ i, m i = 1)
    (hmin : ∀ y, energy v m p - dist p o ^ 2 ≤ energy v m y - dist y o ^ 2)
    (x : TangentCone h p) :
    let T := TangentCone.coneData h p
    ∑ i, m i * T.pairing x (TangentCone.log h p (v i)) ≤
      T.pairing x (TangentCone.log h p o) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    dsimp only
    apply isClosed_le
    all_goals unfold ConeData.pairing ConeData.normSq; fun_prop
  | ih r =>
    dsimp only
    simp_rw [TangentCone.pairing_ray_log]
    have H := mul_le_mul_of_nonneg_left (log_variation h p o v m hs hmin r.point)
      r.weight.coe_nonneg
    rw [Finset.mul_sum] at H
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)) H

theorem cone_energy {X : Type*} [MetricSpace X] (T : ConeData X) (v : Fin 3 → X)
    (m : Vec) (hs : ∑ i, m i = 1) (x : X) :
    energy v m x = T.normSq x + energy v m T.vertex - 2*wt m (fun i => T.pairing x (v i)) := by
  unfold energy wt radii
  simp_rw [T.dist_sq x]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hs, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem recenter_min {X : Type*} [MetricSpace X] (h : CATZero X) (T : ConeData X)
    (p : X) (v : Fin 3 → X) (m : Vec) (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1)
    (hw : ∀ x, wt m (fun i => T.pairing x (v i)) ≤ 0)
    (hp : wt m (fun i => T.pairing p (v i)) = 0) :
    let w := fun i => TangentCone.log h p (v i)
    let o := TangentCone.log h p T.vertex
    ∀ x, energy w m o ≤ energy w m x := by
  intro w o x
  let S := TangentCone.coneData h p
  have hmin (y : X) : energy v m p - dist p T.vertex ^ 2 ≤
      energy v m y - dist y T.vertex ^ 2 := by
    rw [cone_energy T v m hs p, cone_energy T v m hs y, hp, dist_comm p, dist_comm y]
    unfold ConeData.normSq
    linarith only [hw y]
  have H : wt m (fun i => S.pairing x (w i)) ≤ S.pairing x o :=
    log_variation_cone h p T.vertex v m hs hmin x
  have He : wt m (fun i => S.pairing o (w i)) = S.normSq o := by
    have H1 : wt m (fun i => S.pairing o (w i)) ≤ S.pairing o o :=
      log_variation_cone h p T.vertex v m hs hmin o
    rw [S.pairing_self] at H1
    refine le_antisymm H1 ?_
    have hdist : energy w m o ≤ energy v m T.vertex := by
      unfold energy wt radii
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
        (TangentCone.dist_log_le h p T.vertex (v i)) 2) (hm i)
    have hv : energy w m S.vertex = energy v m p := by
      unfold energy wt radii
      exact Finset.sum_congr rfl fun i _ => congrArg (m i * ·) (TangentCone.normSq_log h p (v i))
    have he : S.normSq o = T.normSq p :=
      (TangentCone.normSq_log h p T.vertex).trans (by unfold ConeData.normSq; rw [dist_comm])
    rw [cone_energy S w m hs o, hv, cone_energy T v m hs p, hp] at hdist
    linarith only [hdist, he]
  rw [cone_energy S w m hs o, cone_energy S w m hs x, He]
  linarith only [H, S.dist_sq x o, sq_nonneg (dist x o)]

/-- Logging a metric cone at p preserves every distance to its vertex.
Uses the midpoint argument of Egret, ModSr2CapSound2Split. -/
theorem log_vertex_dist {X : Type*} [MetricSpace X] (h : CATZero X) (T : ConeData X)
    (p v : X) :
    dist (TangentCone.log h p T.vertex) (TangentCone.log h p v) = dist T.vertex v := by
  let q := T.scale 2 p
  have hq : dist T.vertex q = 2 * dist T.vertex p := by
    have H := T.radial_metric 0 2 le_rfl (by norm_num) p p
    rw [T.scale_zero, dist_self] at H
    exact (pow_left_inj₀ dist_nonneg (by positivity) (by decide : 2 ≠ 0)).mp
      (by unfold q; linarith)
  have hq' : dist p q = dist T.vertex p := by
    have H := T.radial_metric 1 2 zero_le_one (by norm_num) p p
    rw [T.scale_one, dist_self] at H
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
      (by unfold q; linarith)
  have hm : h.mid T.vertex q = p :=
    (CATZero.eq_segment_of_dist h (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)
      (by rw [hq]; ring) (by rw [hq',hq]; ring)).symm
  have he : dist v (h.mid T.vertex q) ^ 2 =
      (dist v T.vertex ^ 2 + dist v q ^ 2)/2 - dist T.vertex q ^ 2/4 := by
    have H := T.radial_metric 1 2 zero_le_one (by norm_num) v p
    rw [T.scale_one] at H
    rw [hm,hq,dist_comm v T.vertex]
    unfold q; linarith
  have HH := (TangentCone.midpoint_equality_parallel h v T.vertex q he).2.1
  rw [hm] at HH
  rw [dist_comm, HH, dist_comm]

def sides {X : Type*} [MetricSpace X] (v : Fin 3 → X) : Vec :=
  ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)]

theorem side_at {X : Type*} [MetricSpace X] (v : Fin 3 → X) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : sides v k = dist (v i) (v j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | rfl |
      exact dist_comm _ _

theorem side_nonneg {X : Type*} [MetricSpace X] (v : Fin 3 → X)
    (i : Fin 3) : 0 ≤ sides v i := by fin_cases i <;> exact dist_nonneg

theorem log_sides {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)
    (v : Fin 3 → X) (i : Fin 3) :
    sides (fun j => TangentCone.log h o (v j)) i ≤ sides v i := by
  fin_cases i <;> exact TangentCone.dist_log_le h o _ _

theorem chord_fixed {X : Type*} [MetricSpace X] (h : CATZero X) (v : Fin 3 → X)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    sides (fun a => TangentCone.log h (h.segment (v i) (v j) t) (v a)) k = sides v k := by
  rw [side_at _ hij hik hjk, side_at v hij hik hjk]
  have H := TangentCone.log_dist_on_segment h (v i) (v j) ht
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rwa [(h.segment_spec (v i) (v j)).1,(h.segment_spec (v i) (v j)).2.1] at H

/-- Contact data needed for a single chord. The fixed edge is independent of
the weights. All chords share the same z and ζ. -/
structure Contact (z ζ : ℝ) (d : Vec) (k : Fin 3) (l : Vec) : Prop where
  nonneg : ∀ i, 0 ≤ l i
  upper : ∀ i, l i ≤ d i
  fixed : l k = d k
  axis : z ≤ l 1
  tri : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
    |√(l 0^2 - τ^2*z^2/4) - √(l 2^2 - τ^2*z^2/4)| ≤ √(l 1^2 - τ^2*z^2) ∧
    √(l 1^2 - τ^2*z^2) ≤ √(l 0^2 - τ^2*z^2/4) + √(l 2^2 - τ^2*z^2/4)
  phi : |srPhi (l 0) (l 1) (l 2) z - ζ| ≤ 2 - (l 0 + l 1 + l 2)

theorem Contact.perimeter {z ζ : ℝ} {d l : Vec} {k : Fin 3} (H : Contact z ζ d k l) :
    l 0 + l 1 + l 2 ≤ 2 := by linarith only [H.phi,abs_nonneg (srPhi (l 0) (l 1) (l 2) z - ζ)]

def Chords (m r d : Vec) (z ζ : ℝ) : Prop :=
  ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ (wi wj B : ℝ), 0 < wi → 0 < wj →
    (∀ l, Contact z ζ d k l → wi * l j ^ 2 + wj * l i ^ 2 ≤ B) →
    wi * (d j ^ 2 - 2 * zbD m r d i / m k) + wj * (d i ^ 2 - 2 * zbD m r d j / m k) ≤ B

/-- Pass a linear inequality from differentiability points to prescribed
weights. Only the weights approach a limit, so no continuity of srPhi is needed. -/
theorem pass_weights {μ : ℕ → ℝ} {wi wj A B c M : ℝ} (hi : 0 < wi) (hj : 0 < wj)
    (ht : Tendsto μ atTop (𝓝 (wj/(wi+wj)))) (hn : ∀ n, ∃ p q : ℝ,
    0 ≤ p ∧ p ≤ M ∧ 0 ≤ q ∧ q ≤ M ∧
    (1-μ n)*A + μ n*B ≤ (1-μ n)*p + μ n*q ∧ wi*p+wj*q ≤ c) :
    wi*A + wj*B ≤ c := by
  let W := wi+wj
  let l := wj/W
  have hw : 0 < W := add_pos hi hj
  have he : W*l = wj := mul_div_cancel₀ _ hw.ne'
  have he' : W*(1-l) = wi := by unfold W at *; linarith
  have haux (n : ℕ) : W*((1-μ n)*A+μ n*B) ≤ c+W*|μ n-l| *M := by
    obtain ⟨p,q,hp,hp',hq,hq',heq,hpq⟩ := hn n
    have hh : (μ n-l)*(q-p) ≤ |μ n-l| *M := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have ee : W*((1-μ n)*p+μ n*q) = wi*p + wj*q + W*((μ n-l)*(q-p)) := by
      linear_combination p * he' + q * he
    linarith only [ee, hpq, mul_le_mul_of_nonneg_left heq hw.le, mul_le_mul_of_nonneg_left hh hw.le]
  have hL : Tendsto (fun n => W*((1-μ n)*A+μ n*B)) atTop (𝓝 (W*((1-l)*A+l*B))) :=
    (((tendsto_const_nhds.sub ht).mul_const A).add (ht.mul_const B)).const_mul W
  have hR : Tendsto (fun n => c+W*|μ n-l| *M) atTop (𝓝 (c+W*|l-l| *M)) :=
    tendsto_const_nhds.add ((((ht.sub_const l).abs).const_mul W).mul_const M)
  have H := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall haux)
  simpa only [mul_add, ← mul_assoc, he', he, sub_self, abs_zero, mul_zero, zero_mul, add_zero] using H

theorem chords_of_diff {Y : Type} [MetricSpace Y] (hY : CATZero Y) (v : Fin 3 → Y)
    (p : Y) (m : Vec) (hm : ∀ a, 0 < m a)
    (hmin : ∀ y, energy v m p ≤ energy v m y)
    (z ζ : ℝ)
    (hdiff : let w := fun a => TangentCone.log hY p (v a)
             let h := TangentCone.catZero hY p
             ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ {t f' : ℝ}, 0 < t → t < 1 →
             HasDerivAt (fun μ => dist (w k) (h.segment (w i) (w j) μ) ^ 2) f' t →
             Contact z ζ (sides w) k (sides (fun a =>
               TangentCone.log h (h.segment (w i) (w j) t) (w a)))) :
    Chords m (fun i => dist p (v i)) (sides (fun i => TangentCone.log hY p (v i))) z ζ := by
  let w := fun a => TangentCone.log hY p (v a)
  let h := TangentCone.catZero hY p
  let d := sides w
  intro i j k hij hik hjk wi wj B hi hj hb
  obtain ⟨μ,f',ht,hlim,hf⟩ := sr_diff_seq h (w i) (w j) (w k)
    (div_pos hj (add_pos hi hj)) ((div_lt_one (add_pos hi hj)).mpr (by linarith))
  apply pass_weights (M := d i ^ 2 + d j ^ 2) hi hj hlim
  intro n
  let P := h.segment (w i) (w j) (μ n)
  let lg := fun a => TangentCone.log h P (w a)
  let l := sides lg
  have hc : Contact z ζ d k l := hdiff hij hik hjk (ht n).1 (ht n).2 (hf n)
  refine ⟨l j^2,l i^2,sq_nonneg _,?_,sq_nonneg _,?_,?_,hb l hc⟩
  · exact (pow_le_pow_left₀ (hc.nonneg j) (hc.upper j) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact (pow_le_pow_left₀ (hc.nonneg i) (hc.upper i) 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  · apply sr_B1_from_chord hY v p m hm hmin hik.symm hjk.symm hij (sub_pos.mpr (ht n).2) (ht n).1
    dsimp only
    rw [show 1 - μ n + μ n = 1 by ring, div_one]
    have H := sr_contact_chord_le h (w i) (w j) (w k) (ht n).1 (ht n).2
    rw [show l j = dist (lg i) (lg k) from side_at _ hik hij hjk.symm,
      show l i = dist (lg j) (lg k) from side_at _ hjk hij.symm hik.symm]
    exact H

theorem hemi_chords {W : Type} [MetricSpace W] {T : ConeData W} (h : CATZero W)
    (H : SpectralPlacementPrices ℚ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    (hscale : H.diagonal {T.scale 2 (w 0), T.scale 2 (w 1), T.scale 2 (w 2)} ≤ 2)
    {z : ℝ} (hz : 0 < z)
    (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    (p : W) (m : Vec) (hm : ∀ i, 0 < m i)
    (hmin : ∀ y, energy w m p ≤ energy w m y) :
    ∃ ζ, Chords m (fun i => dist p (w i))
      (sides (fun i => TangentCone.log h p (w i))) z ζ := by
  obtain ⟨ζ,hζ⟩ := sr2Hemi_zeta (hW := h) H hop hu1 w hw hscale hz hcoord
  have hp := sr2Hemi_bary_parallel h hop hu1 w hw m hm (q := p) hmin
  obtain ⟨Hp,hHp⟩ := zt_logPrices H h p
  refine ⟨ζ, chords_of_diff h w p m hm hmin z ζ ?_⟩
  intro u h' i j k hij hik hjk t f' ht ht1 hf
  let Q := h'.segment (u i) (u j) t
  let lg := fun a => TangentCone.log h' Q (u a)
  obtain ⟨F,hF,e0,e1,e2⟩ := sr2Hemi_dom_chord_log H hop hu1 w hw hcoord hp Hp hHp
    hij hik hjk ht ht1 hf
  have hph := hζ F hF
  have ht' := sr2Hemi_tri_ineq F hz hF.1 hF.2.1 hF.2.2.1
  dsimp only at ht'
  rw [e0,e1,e2] at hph ht'
  exact ⟨side_nonneg lg, log_sides h' Q u, chord_fixed h' u hij hik hjk ⟨ht.le,ht1.le⟩,
    ht'.1,ht'.2,hph⟩

theorem fin3_image {X : Type} [DecidableEq X] (u : Fin 3 → X) :
    Finset.univ.image u = {u 0, u 1, u 2} := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- From an upper touching cylinder to the simultaneous fixed-edge chord
inequalities. The radii in the conclusion are the original barycentric radii. -/
theorem support_chords {X : Type} [MetricSpace X] [CompleteSpace X] (h : CATZero X)
    (H : SpectralPlacementPrices ℚ X) (u : Fin 3 → X) (hu : H.diagonal (Finset.univ.image u) ≤ 1)
    (o : X) (m g a : Vec)
    (hm : m ∈ simplex3) (hp : ∀ i, 0 < m i)
    (ho : energy u m o = var3 u m) (hpar : MajorAt u m g a) (ha : wt m a = 0)
    (b : ℝ) (hb : 0 < b) (ha0 : a 0 - a 1 = -b/2) (ha2 : a 2 - a 1 = b/2) :
    ∃ (z ζ : ℝ) (d : Vec), b ≤ z ∧ (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ sides u i) ∧
      Chords m (fun i => dist o (u i)) d z ζ := by
  let T := TangentCone.coneData h o
  let h' := TangentCone.catZero h o
  let v := fun i => TangentCone.log h o (u i)
  obtain ⟨p,hp1,hpa⟩ := contact_support h u o m g a hm hp ho hpar ha
  let L := dist T.vertex p
  have hL : 0 < L := by
    apply dist_pos.mpr
    intro he
    have heq (i : Fin 3) : 0 = a i := by
      rw [← hpa i, ← he]; exact (T.pairing_vertex (v i)).symm
    linarith only [heq 0,heq 1,ha0,hb]
  have hL1 : L ≤ 1 := by
    change L^2 ≤ 1 at hp1
    nlinarith
  let z := b/L
  have hz : 0 < z := div_pos hb hL
  let W := TangentCone.coneData h' p
  let w := fun i => TangentCone.log h' p (v i)
  let q := TangentCone.log h' p T.vertex
  let h'' := TangentCone.catZero h' p
  let w' := fun i => TangentCone.log h'' q (w i)
  obtain ⟨H',hH'⟩ := zt_logPrices H h o
  obtain ⟨H'',_,hH''⟩ := sr_zt_logPrices_scale H' h' p
  have hscale : H''.diagonal {W.scale 2 (w 0),W.scale 2 (w 1),W.scale 2 (w 2)} ≤ 2 := by
    have hh := (hH'' v).trans (mul_le_mul_of_nonneg_left ((hH' u).trans hu) zero_le_two)
    rw [mul_one, fin3_image] at hh
    exact hh
  obtain ⟨up,um,hop,hu1,hw,hc⟩ := sr2CS2_split h o v p hL
  have he (i : Fin 3) : W.pairing up (w i) = (a i - L^2)/L := by
    rw [← hpa i]; exact hc i
  have hcoord : W.pairing up (w 0) - W.pairing up (w 1) = -z / 2 ∧
      W.pairing up (w 2) - W.pairing up (w 1) = z / 2 := by
    rw [he, he, he, ← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      ha0, ha2]
    unfold z; constructor <;> ring
  have hmin (y : X) : energy u m o ≤ energy u m y := ho.le.trans (var3_le u hm.1 y)
  have hw' (x) : wt m (fun i => T.pairing x (v i)) ≤ 0 :=
    zb_wpairing_cone h o u m hm.1 hmin x
  have hp' : wt m (fun i => T.pairing p (v i)) = 0 := by
    rw [show (fun i => T.pairing p (v i)) = a from funext hpa]
    exact ha
  have hmw : ∀ y, energy w m q ≤ energy w m y := recenter_min h' T p v m hm.1 hm.2 hw' hp'
  obtain ⟨ζ,hζ⟩ := hemi_chords h'' H'' hop hu1 w hw hscale hz hcoord q m hp hmw
  have hr : (fun i => dist q (w i)) = (fun i => dist o (u i)) := by
    funext i
    exact (log_vertex_dist h' T p (v i)).trans (TangentCone.dist_vertex_log h o (u i))
  rw [hr] at hζ
  exact ⟨z,ζ,sides w',(le_div_iff₀ hL).mpr (mul_le_of_le_one_right hb.le hL1),
    side_nonneg _,fun i => (log_sides h'' q w i).trans
      ((log_sides h' p v i).trans (log_sides h o u i)),hζ⟩

end MinPlus38
end
