import Submission.Egret.ModZbChord

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Classical Filter Topology
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open APSPResearch.Modular
namespace MinPlus38

/-- A family of uniformly strongly convex costs closed under mixing has a common
sublevel point as soon as every single cost has one. No compactness of X is used. -/
theorem simultaneous {X : Type*} [MetricSpace X] [CompleteSpace X]
    {I : Type*} [Nonempty I] (W : I → X → ℝ) (C : ℝ)
    (hc : ∀ i, Continuous (W i))
    (center : ∀ i, ∃ x, ∀ y, W i x + dist x y ^ 2 ≤ W i y)
    (test : ∀ i, ∃ x, W i x ≤ C)
    (mix : ∀ i j t, 0 ≤ t → t ≤ 1 → ∃ k, ∀ y, W k y = (1-t)*W i y + t*W j y) :
    ∃ x, ∀ i, W i x ≤ C := by
  choose P hP using center
  let v (i : I) := W i (P i)
  have hmin (i : I) (x : X) : v i + dist (P i) x ^ 2 ≤ W i x := hP i x
  let S := Set.range v
  have hn : S.Nonempty := Set.range_nonempty v
  have hub : ∀ i, v i ≤ C := by
    intro i
    obtain ⟨x,hx⟩ := test i
    linarith only [hmin i x, sq_nonneg (dist (P i) x), hx]
  have hb : BddAbove S := ⟨C, Set.forall_mem_range.mpr hub⟩
  let s := sSup S
  have hs (i : I) : v i ≤ s := le_csSup hb (Set.mem_range_self i)
  have hsC : s ≤ C := csSup_le hn (Set.forall_mem_range.mpr hub)
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_tendsto_sSup hn hb
  change ∀ n, ∃ i, v i = r n at hr'
  choose u hu using hr'
  have ht : Tendsto (fun n => v (u n)) atTop (𝓝 s) := by simpa only [show (fun n => v (u n)) = r from funext hu] using hr
  have hmix (i j : I) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
      ∃ y, (1-t)*(v i + dist (P i) y ^ 2) + t*W j y ≤ s := by
    obtain ⟨k,hk⟩ := mix i j t h0 h1
    refine ⟨P k, ?_⟩
    calc
      _ ≤ (1-t)*W i (P k) + t*W j (P k) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hmin _ _) (by linarith)) le_rfl
      _ = v k := (hk _).symm
      _ ≤ s := hs k
  have cauchy : CauchySeq (fun n => P (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
      (Ioi_mem_nhds (show s-ε^2/10<s by nlinarith)))
    refine ⟨N, ?_⟩
    intro m hm n hnn
    obtain ⟨y,hy⟩ := hmix (u m) (u n) (1/2) (by norm_num) (by norm_num)
    have e1 : s-ε^2/10 < v (u m) := hN m hm
    have e2 : s-ε^2/10 < v (u n) := hN n hnn
    have ell : dist (P (u m)) y + dist (P (u n)) y < ε := by
      apply (sq_lt_sq₀ (by positivity) he.le).mp
      nlinarith only [hy, e1, e2, hmin (u n) y,
        sq_nonneg (dist (P (u m)) y - dist (P (u n)) y), sq_nonneg ε]
    exact lt_of_le_of_lt (dist_triangle_right _ _ _) ell
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨x,fun j => le_trans ?_ hsC⟩
  by_contra! h
  let b := (W j x+s)/2
  have hbs : s < b := by unfold b; linarith
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.1
    ((hc j).continuousAt (x := x) |>.eventually
      (Ioi_mem_nhds (show b < W j x by unfold b; linarith)))
  have hnon : 0 ≤ s-v j := sub_nonneg.mpr (hs j)
  let t := min (1/2 : ℝ) (δ^2/(32*(s-v j+1)))
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : t*(s-v j+1) ≤ δ^2/32 := by
    have H := (le_div_iff₀ (show 0 < 32*(s-v j+1) by positivity)).mp
      (show t ≤ δ^2/(32*(s-v j+1)) from min_le_right _ _)
    linarith
  have h1 : s-t*(b-s) < s := sub_lt_self _ (mul_pos ht0 (sub_pos.mpr hbs))
  have h2 : s-δ^2/32 < s := by nlinarith
  obtain ⟨n,hxn,hvn,hwn⟩ := ((hx.eventually (Metric.ball_mem_nhds x (half_pos hδ))).and
    ((ht.eventually (Ioi_mem_nhds h1)).and (ht.eventually (Ioi_mem_nhds h2)))).exists
  change dist (P (u n)) x < δ/2 at hxn
  change s-t*(b-s)<v (u n) at hvn
  change s-δ^2/32<v (u n) at hwn
  obtain ⟨y,hy⟩ := hmix (u n) j t ht0.le (by linarith)
  have hminj : v j ≤ W j y := le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hmin j y)
  have hcomp := mul_le_mul_of_nonneg_left (hs (u n)) ht0.le
  have hdy : dist (P (u n)) y < δ/2 := by
    apply (sq_lt_sq₀ dist_nonneg (half_pos hδ).le).mp
    nlinarith only [hy,hwn,ht2,hcomp,mul_le_mul_of_nonneg_left hminj ht0.le,
      mul_le_mul_of_nonneg_right ht1 (sq_nonneg (dist (P (u n)) y)),ht0]
  have hby : b < W j y := hnear (lt_of_le_of_lt (dist_triangle_left y x (P (u n)))
    (by linarith))
  nlinarith only [hy,hvn,hcomp,mul_lt_mul_of_pos_left hby ht0,
    mul_nonneg (show 0 ≤ 1-t by linarith) (sq_nonneg (dist (P (u n)) y))]

/-- Cauchy inequality for a metric cone. -/
theorem radial_bound {X : Type*} [MetricSpace X] (T : ConeData X) (x y : X) :
    T.pairing x y ≤ dist T.vertex x * dist T.vertex y := by
  have h := sq_le_sq.mpr (le_trans (abs_dist_sub_le x y T.vertex) (le_abs_self _))
  rw [dist_comm x T.vertex, dist_comm y T.vertex] at h
  unfold ConeData.pairing ConeData.normSq
  linarith

/-- A conic alternative. A vector with the stated paired coordinates exists
if the dual quadratic program passes every nonnegative test. -/
theorem conic_support {X : Type*} [MetricSpace X] [CompleteSpace X]
    {ι : Type*} [Fintype ι] (h : CATZero X) (T : ConeData X) (v : ι → X) (a m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (ha : ∑ i, m i * a i = 0)
    (hw : ∀ x, ∑ i, m i * T.pairing x (v i) ≤ 0)
    (test : ∀ n : ι → ℝ, (∀ i, 0 ≤ n i) → ∃ x,
      T.normSq x + ∑ i, n i * (a i - T.pairing x (v i)) ≤ 1) :
    ∃ x, T.normSq x ≤ 1 ∧ ∀ i, T.pairing x (v i) = a i := by
  let I := {n : ι → ℝ // ∀ i, 0 ≤ n i}
  let z : I := ⟨fun _ => 0, fun _ => le_rfl⟩
  have : Nonempty I := ⟨z⟩
  have : Nonempty X := ⟨T.vertex⟩
  let W (n : I) (x : X) := T.normSq x + ∑ i, n.val i * (a i - T.pairing x (v i))
  have hc : ∀ n, Continuous (W n) := by
    intro n
    unfold W ConeData.pairing ConeData.normSq
    fun_prop
  have ht : (1/2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let M (x y : X) := h.segment x y (1/2)
  have hM (x y : X) : dist x (M x y) = dist x y / 2 := by
    unfold M
    rw [CATZero.segment_left h x y ht]; ring
  have center (n : I) : ∃ x, ∀ y, W n x + dist x y ^ 2 ≤ W n y := by
    have hb : BddBelow (Set.range (W n)) := by
      let R := ∑ i, n.val i * dist T.vertex (v i)
      refine ⟨(∑ i, n.val i * a i) - (R/2)^2, ?_⟩
      rintro _ ⟨x,rfl⟩
      have he : (∑ i, n.val i * a i) - dist T.vertex x * R ≤
          ∑ i, n.val i * (a i - T.pairing x (v i)) := by
        unfold R
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (radial_bound T x (v i)) (n.property i)]
      change _ ≤ T.normSq x + _
      unfold ConeData.normSq
      linarith only [he, sq_nonneg (dist T.vertex x - R/2)]
    have hmid (x y : X) : W n (M x y) ≤ (W n x + W n y) / 2 - dist x y ^ 2 / 4 := by
      have he : (∑ i, n.val i * (a i - T.pairing (M x y) (v i))) ≤
          ((∑ i, n.val i * (a i - T.pairing x (v i))) +
          (∑ i, n.val i * (a i - T.pairing y (v i)))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_le_sum
        intro i _
        have hseg := T.pairing_segment h (v i) x y ht
        rw [T.pairing_comm (v i) x, T.pairing_comm (v i) y, T.pairing_comm (v i)] at hseg
        unfold M
        linarith only [mul_le_mul_of_nonneg_left hseg (n.property i)]
      unfold W M
      unfold M at he
      rw [T.normSq_segment h x y ht]
      linarith only [he]
    obtain ⟨p,hp⟩ := strongly_convex_minimum M (W n) (hc n) hb hmid
    exact ⟨p, strongly_convex_variance M hM (W n) hmid p hp⟩
  have mix (n p : I) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
      ∃ k, ∀ y, W k y = (1-t)*W n y + t*W p y := by
    refine ⟨⟨fun i => (1-t)*n.val i + t*p.val i, fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (n.property i))
        (mul_nonneg h0 (p.property i))⟩, ?_⟩
    intro y
    unfold W
    rw [mul_add (1-t), mul_add t (T.normSq y), Finset.mul_sum, Finset.mul_sum,
      add_add_add_comm ((1-t)*_), ← Finset.sum_add_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by dsimp; ring
  obtain ⟨x,hx⟩ := simultaneous W 1 hc center (fun n => test _ n.property) mix
  have hx0 : T.normSq x ≤ 1 := by simpa [W,z] using hx z
  have hlo (i : ι) : a i ≤ T.pairing x (v i) := by
    by_contra! hn
    let r := 2/(a i - T.pairing x (v i))
    have hr : 0 < r := div_pos two_pos (sub_pos.mpr hn)
    let n : I := ⟨fun j => if j = i then r else 0, fun j => by dsimp; split <;> linarith⟩
    have he := hx n
    simp only [W, n, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    have hr' : r * (a i - T.pairing x (v i)) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hn).ne'
    linarith only [he, hr', T.normSq_nonneg x]
  let g (i : ι) := m i * (T.pairing x (v i) - a i)
  have hg (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ g i :=
    mul_nonneg (hm i).le (sub_nonneg.mpr (hlo i))
  have he : ∑ i, g i = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hg)
    simp only [g, mul_sub, Finset.sum_sub_distrib, ha, sub_zero]
    exact hw x
  refine ⟨x,hx0,fun i => sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hg).mp he i (Finset.mem_univ _))).resolve_left (hm i).ne'

end MinPlus38
end
