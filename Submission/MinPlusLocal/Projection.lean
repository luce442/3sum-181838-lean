import Submission.MinPlusLocal.ConicSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

abbrev Vec := Fin 3 → ℝ
abbrev simplex3 := stdSimplex ℝ (Fin 3)

def wt (m a : Vec) : ℝ := ∑ i, m i * a i
def move (m v : Vec) (t : ℝ) : Vec := fun i => m i + t * v i
def toward (m n : Vec) : Vec := fun i => n i - (∑ j, n j) * m i

theorem wt_move (m v a : Vec) (t : ℝ) : wt (move m v t) a = wt m a + t * wt v a := by
  simp only [wt, move, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem wt_toward (m n a : Vec) : wt (toward m n) a = wt n a - (∑ i, n i) * wt m a := by
  unfold wt toward
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem toward_zero (m n : Vec) (h : m ∈ simplex3) : ∑ i, toward m n i = 0 := by
  simp only [toward, Finset.sum_sub_distrib, ← Finset.mul_sum, h.2, mul_one, sub_self]

theorem move_positive {m : Vec} (hm : ∀ i, 0 < m i) (v : Vec) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < move m v t i := by
  apply eventually_all.mpr
  intro i
  have h : Continuous (fun t => move m v t i) := by unfold move; fun_prop
  exact h.continuousAt.eventually (eventually_gt_nhds (by simpa [move] using hm i))

section Variance
variable {X : Type*} [MetricSpace X] (u : Fin 3 → X)

def radii (o : X) : Vec := fun i => dist o (u i) ^ 2
def energy (m : Vec) (o : X) : ℝ := wt m (radii u o)
def var3 (m : Vec) : ℝ := ⨅ o : X, energy u m o

theorem var3_le {m : Vec} (hm : ∀ i, 0 ≤ m i) (o : X) : var3 u m ≤ energy u m o := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  unfold energy wt radii
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)

theorem var3_point [CompleteSpace X] (h : CATZero X) {m : Vec} (hm : m ∈ simplex3) :
    ∃ o, energy u m o = var3 u m := by
  have : Nonempty X := ⟨u 0⟩
  let M (x y : X) := h.segment x y (1/2)
  have hb : BddBelow (Set.range (energy u m)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    unfold energy wt radii
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hm.1 i) (sq_nonneg _)
  have hc : Continuous (energy u m) := by unfold energy wt radii; fun_prop
  have hmid (x y : X) : energy u m (M x y) ≤
      (energy u m x + energy u m y) / 2 - dist x y ^ 2 / 4 := by
    have htest (i : Fin 3) : m i * dist (M x y) (u i) ^ 2 ≤
        (m i * dist x (u i) ^ 2 + m i * dist y (u i) ^ 2) / 2 - m i * dist x y ^ 2 / 4 := by
      have hz := CATZero.segment_cn h x y (u i) (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)
      unfold M
      rw [dist_comm (u i), dist_comm (u i), dist_comm (u i)] at hz
      linarith only [mul_le_mul_of_nonneg_left hz (hm.1 i)]
    have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => htest i
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul, hm.2, one_mul] at H
    exact H
  obtain ⟨o, ho⟩ := strongly_convex_minimum M (energy u m) hc hb hmid
  exact ⟨o, le_antisymm (le_ciInf ho) (var3_le u hm.1 o)⟩

theorem var3_max [CompleteSpace X] (h : CATZero X) (U : Vec → ℝ) (hu : Continuous U)
    (n : Vec) (hn : n ∈ simplex3) :
    ∃ m ∈ simplex3, ∀ p ∈ simplex3, var3 u p - U p ≤ var3 u m - U m := by
  have hsc : UpperSemicontinuousOn (fun m => var3 u m - U m) simplex3 := by
    intro m hm b hmb
    obtain ⟨o,ho⟩ := var3_point u h hm
    have hc : Continuous (fun x => energy u x o - U x) := by unfold energy wt; fun_prop
    have hb : energy u m o - U m < b := by rw [ho]; exact hmb
    filter_upwards [self_mem_nhdsWithin,
      (hc.continuousAt.eventually (eventually_lt_nhds hb)).filter_mono
        (nhdsWithin_le_nhds (s := simplex3))] with p hp he
    exact lt_of_le_of_lt (sub_le_sub (var3_le u hp.1 o) le_rfl) he
  obtain ⟨m,hm,hp⟩ := hsc.exists_isMaxOn ⟨n,hn⟩ (isCompact_stdSimplex ℝ (Fin 3))
  exact ⟨m,hm,fun _ hq => hp hq⟩
end Variance

/-- An upper supporting parabolic cylinder for the variance, locally on each line. -/
def MajorAt {X : Type*} [MetricSpace X] (u : Fin 3 → X) (m g a : Vec) : Prop :=
  ∀ v : Vec, (∑ i, v i) = 0 → ∀ᶠ t in 𝓝 (0 : ℝ),
    var3 u (move m v t) ≤ var3 u m + t * wt v g - t^2 * (wt v a)^2

section
variable {X : Type*} [MetricSpace X] [CompleteSpace X] (h : CATZero X)
  (u : Fin 3 → X) (o : X) (m g a : Vec)
  (hm : m ∈ simplex3) (hp : ∀ i, 0 < m i)
  (ho : energy u m o = var3 u m) (hpar : MajorAt u m g a)
include h hm hp ho hpar

theorem support_estimate (n : Vec) :
    let T := TangentCone.coneData h o
    let v := fun i => TangentCone.log h o (u i)
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x,
      T.normSq x + t * (wt (toward m n) (radii u o) - wt (toward m n) g) +
        t^2 * (wt (toward m n) a)^2 ≤ 2*t*wt n (fun i => T.pairing x (v i)) := by
  intro T v
  let d := toward m n
  have hd : (∑ i, d i) = 0 := toward_zero m n hm
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 - t * (∑ i, n i) := by
    have hc : Continuous (fun t : ℝ => 1 - t * (∑ i, n i)) := by fun_prop
    exact (hc.continuousAt (x := 0)).eventually
      (eventually_ge_nhds (by simp))
  filter_upwards [(move_positive hp d).filter_mono nhdsWithin_le_nhds,
    (hpar d hd).filter_mono nhdsWithin_le_nhds, e.filter_mono nhdsWithin_le_nhds] with t ht hF ht'
  let p := move m d t
  have hs : p ∈ simplex3 := by
    refine ⟨fun i => (ht i).le, ?_⟩
    simp only [p, move, Finset.sum_add_distrib, ← Finset.mul_sum, hd, hm.2, mul_zero, add_zero]
  obtain ⟨y, hy⟩ := var3_point u h hs
  let x := TangentCone.log h o y
  let f : Vec := fun i => T.pairing x (v i)
  have hf : wt m f ≤ 0 := zb_wpairing_cone h o u m hm.1
    (fun q => le_trans ho.le (var3_le u hm.1 q)) x
  have he : T.normSq x + wt p (radii u o) - 2 * wt p f ≤ energy u p y := by
    have he' (i : Fin 3) : p i * (T.normSq x + radii u o i - 2 * f i) ≤
        p i * dist y (u i) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (hs.1 i)
      change T.normSq x + dist o (u i) ^ 2 - 2 * T.pairing x (v i) ≤ _
      rw [← TangentCone.normSq_log h o (u i)]
      rw [← T.dist_sq x (v i)]
      exact pow_le_pow_left₀ dist_nonneg (TangentCone.dist_log_le h o y (u i)) _
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => he' i
    simp only [mul_sub, mul_add, mul_left_comm (p _) 2, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs.2, one_mul] at hsum
    exact hsum
  change wt m (radii u o) = var3 u m at ho
  rw [hy] at he
  unfold p at he
  rw [wt_move, wt_move, wt_toward m n f] at he
  refine ⟨x,?_⟩
  change T.normSq x + t * (wt d (radii u o) - wt d g) + t^2*(wt d a)^2 ≤ 2*t*wt n f
  unfold d at *
  linarith only [he, ho, hF, mul_nonpos_of_nonneg_of_nonpos ht' hf]
end

section
variable {X : Type*} [MetricSpace X] [CompleteSpace X] (h : CATZero X)
  (u : Fin 3 → X) (o : X) (m g a : Vec)
  (hm : m ∈ simplex3) (hp : ∀ i, 0 < m i)
  (ho : energy u m o = var3 u m) (hpar : MajorAt u m g a)
include h hm hp ho hpar

theorem first_estimate (n : Vec) (hn : ∀ i, 0 ≤ n i) :
    wt (toward m n) (radii u o) ≤ wt (toward m n) g := by
  let T := TangentCone.coneData h o
  let v := fun i => TangentCone.log h o (u i)
  let R := ∑ i, n i * dist T.vertex (v i)
  let D := wt (toward m n) (radii u o) - wt (toward m n) g
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), D ≤ t*R^2 := by
    filter_upwards [self_mem_nhdsWithin, support_estimate h u o m g a hm hp ho hpar n]
      with t ht hest
    change 0 < t at ht
    obtain ⟨x,hx⟩ := hest
    have hv : wt n (fun i => T.pairing x (v i)) ≤ dist T.vertex x * R := by
      unfold R wt
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        linarith only [mul_le_mul_of_nonneg_left (radial_bound T x (v i)) (hn i)]
    change T.normSq x + t*D + t^2*(wt (toward m n) a)^2 ≤
      2*t*wt n (fun i => T.pairing x (v i)) at hx
    unfold ConeData.normSq at hx
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hx, mul_le_mul_of_nonneg_left hv ht.le, sq_nonneg (dist T.vertex x-t*R),
      mul_nonneg (sq_nonneg t) (sq_nonneg (wt (toward m n) a))]
  have ht : Tendsto (fun t : ℝ => t*R^2) (𝓝[>] 0) (𝓝 (0*R^2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul tendsto_const_nhds)
  have HH := le_of_tendsto_of_tendsto tendsto_const_nhds ht H
  rw [zero_mul] at HH
  exact sub_nonpos.mp HH

theorem contact_gradient (i : Fin 3) :
    radii u o i = g i + var3 u m - wt m g := by
  let e : Vec := fun j => g j + var3 u m - wt m g - radii u o j
  have he (j : Fin 3) : 0 ≤ e j := by
    let n : Vec := fun k => if k = j then 1 else 0
    have H := first_estimate h u o m g a hm hp ho hpar n (by intro k; unfold n; split <;> norm_num)
    rw [wt_toward, wt_toward, show wt m (radii u o) = var3 u m from ho] at H
    have hw (b : Vec) : wt n b = b j := by
      simp only [wt, n, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hw, hw, show (∑ k, n k) = 1 by simp [n]] at H
    unfold e
    linarith
  have hall : ∑ j, m j * e j = 0 := by
    have hw : wt m e = wt m g + (∑ j, m j) * var3 u m - (∑ j, m j)*wt m g -
        wt m (radii u o) := by
      simp only [wt, e, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul]
    rw [hm.2, show wt m (radii u o) = var3 u m from ho] at hw
    change wt m e = 0
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (hp j).le (he j))).mp hall i (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hp i).ne')).symm
end

/-- At an interior maximum of the variance minus a quadratic barrier, the same
cone point gives the prescribed linear functional on all three logarithms. -/
theorem contact_support {X : Type*} [MetricSpace X] [CompleteSpace X] (h : CATZero X)
    (u : Fin 3 → X) (o : X) (m g a : Vec)
    (hm : m ∈ simplex3) (hp : ∀ i, 0 < m i)
    (ho : energy u m o = var3 u m) (hpar : MajorAt u m g a)
    (ha : wt m a = 0) :
    let T := TangentCone.coneData h o
    ∃ x, T.normSq x ≤ 1 ∧ ∀ i, T.pairing x (TangentCone.log h o (u i)) = a i := by
  intro T
  let v := fun i => TangentCone.log h o (u i)
  have hmin (y : X) : energy u m o ≤ energy u m y := le_trans ho.le (var3_le u hm.1 y)
  apply conic_support (TangentCone.catZero h o) T v a m hp ha
    (zb_wpairing_cone h o u m hm.1 hmin)
  intro n _
  obtain ⟨t, ht, x, hx⟩ := ((eventually_mem_nhdsWithin.and
    (support_estimate h u o m g a hm hp ho hpar n))).exists
  change 0 < t at ht
  let f : Vec := fun i => T.pairing x (v i)
  have h0 : wt (toward m n) (radii u o) = wt (toward m n) g := by
    let d := toward m n
    have he : wt d (radii u o) = wt d g + (∑ i, d i)*(var3 u m - wt m g) := by
      unfold wt
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        have H := contact_gradient h u o m g a hm hp ho hpar i
        unfold wt at H
        rw [H]; ring
    rw [show (∑ i, d i) = 0 from toward_zero m n hm, zero_mul, add_zero] at he
    exact he
  rw [h0, sub_self, mul_zero, add_zero, wt_toward, ha, mul_zero, sub_zero] at hx
  change T.normSq x + t^2*(wt n a)^2 ≤ 2*t*wt n f at hx
  let r := 1/(2*t)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨T.scale r x,?_⟩
  have hsum : (∑ i, n i * (a i - T.pairing (T.scale r x) (v i))) =
      wt n a - r*wt n f := by
    unfold wt
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [T.pairing_scale_left hr.le]; unfold f; ring
  rw [hsum, T.normSq_scale hr.le]
  have hv : r^2*T.normSq x + (wt n a)^2/4 ≤ r*wt n f := by
    unfold r
    field_simp
    linarith only [hx]
  linarith only [hv, sq_nonneg (wt n a - 2)]

end MinPlus38
end
