/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvBPath of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvBBase
import Submission.Egret.ModSr2CapIvADual
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part B: `setAngles` and `mkPath` (ModSr2CapIvBPath)

* `sr2IvB_setAngles`: for every real `m ≥ min(s₀, s₂) − .724` (`s_i` enclosed by the box) and
  `I = √(1 − 1/(4m²))` (cap.md §4, `s₁ = 1`): `m > 1/2`, `0 < I ≤ 1`, `0 ≤ α ≤ I²/6`,
  `lowerB ≤ 2I/π`, `factor ≥ 1/I` (all three are points).
* `sr2IvB_mkPath_basic`: the structure of the path (`box`, `sign`, `step`, `slope`, `aux`, the
  vertex records `sr2IvVert`, `setAngles`, the point ends `left ≤ 0 ≤ right`).
* `sr2IvB_mkPath_HP`: `H_i ∋ hd_i/B_i`, `P_i ∋ sign·pd_i/B_i`, `B_i > 0`.
* `sr2IvB_vert`: the vertex records enclose `U = P·x`, `T = H·x`, `A = Σx + u₀U` (`sr2IvA`),
  `Z = T + λU` (`sr2IvZ`).
* `sr2IvB_mkPath_vminus` / `_vplus`: the vertex tests of `sr2Perp_minus` / `sr2Perp_plus` at
  `v₋ = left`, `v₊ = right`, at every point of the hull of the vertices.
* `sr2IvB_mkPath_pos`: `u(v) = u₀ + λv > 0` and `N_i(v) = B_i + sign·u(v)·pd_i + v·hd_i > 0` on
  `[left, right]`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBPath

/-- `A(x) = Σx + u₀ P·x`. -/
noncomputable def sr2IvA (P : Fin 3 → ℝ) (u0 : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + u0 * sr2Dot P x

/-- `Z(x) = H·x + λ P·x`. -/
noncomputable def sr2IvZ (H P : Fin 3 → ℝ) (lam : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  sr2Dot H x + lam * sr2Dot P x

/-- The vertex record of `mkPath`. -/
def sr2IvVert (H P : V3) (step slope : SrIval) (x : V3) : Vert :=
  { U := dot3 x P, T := dot3 x H, A := add (sum3 x) (mul step (dot3 x P)),
    Z := add (dot3 x H) (mul slope (dot3 x P)) }

/-! ## `setAngles` -/

theorem sr2IvB_setAngles {box : Box} {factor lowerB alpha : SrIval}
    (h : setAngles box = some (factor, lowerB, alpha))
    (s0 s2 : ℝ) (hs0 : box.s0.mem s0) (hs2 : box.s2.mem s2) (m : ℝ)
    (hm : min s0 s2 - 724 / 1000 ≤ m) :
    1 / 2 < m ∧ 0 < Real.sqrt (1 - 1 / (4 * m ^ 2)) ∧ Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ 1 ∧
    alpha.lo = alpha.hi ∧ 0 ≤ alpha.loVal ∧
    alpha.loVal ≤ Real.sqrt (1 - 1 / (4 * m ^ 2)) ^ 2 / 6 ∧
    lowerB.lo = lowerB.hi ∧ lowerB.loVal ≤ 2 * Real.sqrt (1 - 1 / (4 * m ^ 2)) / Real.pi ∧
    factor.lo = factor.hi ∧ 1 / Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ factor.loVal := by
  unfold setAngles at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨q, hq, r, hr, F, hF, LB, hLB, rfl, rfl, rfl⟩ := h
  have hT := sr2IvB_T
  set a := sub (minLo box.s0 [box.s2]) cutI with ha_def
  have hmin := sr2IvB_mem_loVal (sr2IvB_minLo_pt box.s0 [box.s2])
  have hcut : cutI.mem ((724 : ℤ) / (1000 : ℤ) : ℝ) := sr2IvB_mem_ofQ (by norm_num)
  push_cast at hcut
  have ha : a.mem ((minLo box.s0 [box.s2]).loVal - 724 / 1000) := mem_sub hmin hcut
  set ar := (minLo box.s0 [box.s2]).loVal - 724 / 1000 with har_def
  have har : 1 / 2 < ar := by
    have h1 : ((srTick : ℤ) : ℝ) < 2 * (a.lo : ℝ) := by exact_mod_cast hc
    have := ha.1; nlinarith
  have harm : ar ≤ m := by
    have h0 : (minLo box.s0 [box.s2]).loVal ≤ s0 := sr2IvB_minLo_le hs0
    have h2 : (minLo box.s0 [box.s2]).loVal ≤ s2 := sr2IvB_minLo_le' (List.mem_singleton_self _) hs2
    have := le_min h0 h2
    linarith
  have hm2 : 1 / 2 < m := lt_of_lt_of_le har harm
  -- `q ∋ 1/(4 ar²)`, `r ∋ √(1 − 1/(4 ar²))`
  have hq' := (mem_div (sr2IvB_mem_ofI 1) (mem_mulInt (n := 4) (mem_sq ha)) hq).2
  push_cast at hq'
  obtain ⟨hrad0, hr'⟩ := mem_sqrt (sr2IvB_mem_isub 1 hq') hr
  push_cast at hr' hrad0
  set Ia := Real.sqrt (1 - 1 / (4 * ar ^ 2)) with hIa
  set Im := Real.sqrt (1 - 1 / (4 * m ^ 2)) with hIm
  have hIaIm : Ia ≤ Im := by
    apply Real.sqrt_le_sqrt
    have : 1 / (4 * m ^ 2) ≤ 1 / (4 * ar ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    linarith
  have hIm0 : 0 < Im := by
    apply Real.sqrt_pos.mpr
    have : 1 / (4 * m ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hIm1 : Im ≤ 1 := by
    rw [hIm, Real.sqrt_le_one]
    have : 0 ≤ 1 / (4 * m ^ 2) := by positivity
    linarith
  -- `j = lower r`
  set jv := r.loVal with hjv
  have hj : (lower r).mem jv := sr2IvB_lower_mem r
  have hjI : jv ≤ Ia := sr2IvB_loVal_le hr'
  obtain ⟨hjpos, hF'⟩ := mem_div (sr2IvB_mem_ofI 1) hj hF
  push_cast at hF'
  have hLB' := (mem_div (mem_mulInt (n := 2) hj) mem_piHi hLB).2
  push_cast at hLB'
  have hal := sr2IvB_mem_divN (b := 6) (by norm_num) (mem_sq hj)
  push_cast at hal
  have hjIm : jv ≤ Im := hjI.trans hIaIm
  refine ⟨hm2, hIm0, hIm1, rfl, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · have hrlo : 0 < r.lo := by
      have : (0 : ℝ) < r.lo := by
        have := hj.2; simp only [lower] at this
        nlinarith
      exact_mod_cast this
    have hsq : 0 ≤ (SrIval.sq (lower r)).lo := by
      unfold SrIval.sq; rw [if_pos (by simp only [lower]; exact hrlo.le)]
      unfold SrIval.mul; rw [if_pos (by simp only [lower]; exact ⟨hrlo.le, hrlo.le⟩)]
      simp only [lower, srFloorDiv]
      exact Int.ediv_nonneg (mul_nonneg hrlo.le hrlo.le) srTick_pos.le
    have : 0 ≤ (lower (divN (SrIval.sq (lower r)) 6)).lo := by
      simp only [lower, divN, srFloorDiv]; exact Int.ediv_nonneg hsq (by norm_num)
    exact div_nonneg (by exact_mod_cast this) hT.le
  · have h1 := sr2IvB_lower_le hal
    have : jv ^ 2 ≤ Im ^ 2 := pow_le_pow_left₀ hjpos.le hjIm 2
    linarith
  · have h1 := sr2IvB_lower_le hLB'
    have h2 : 2 * jv / (22 / 7) ≤ 2 * jv / Real.pi :=
      div_le_div_of_nonneg_left (by linarith) Real.pi_pos pi_lt_22_div_7.le
    have h3 : 2 * jv / Real.pi ≤ 2 * Im / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    linarith
  · have h1 := sr2IvB_upper_ge hF'
    have h2 : 1 / Im ≤ 1 / jv := one_div_le_one_div_of_le hjpos hjIm
    linarith

/-- **`setAngles` with `sum_clip`** (cap.md §4): the `factor` facts of `sr2IvB_setAngles`, and
`lowerB ≤ 2I₊/π`, `0 ≤ α ≤ I₊²/6` for `I₊ = √(1 − 1/Σ²)`, `Σ = s₀ + s₂ − .724 > 1`. -/
theorem sr2IvB_setAnglesClip {box : Box} {factor lowerB alpha : SrIval}
    (h : setAnglesClip box = some (factor, lowerB, alpha))
    (s0 s2 : ℝ) (hs0 : box.s0.mem s0) (hs2 : box.s2.mem s2) (m : ℝ)
    (hm : min s0 s2 - 724 / 1000 ≤ m) :
    1 / 2 < m ∧ 0 < Real.sqrt (1 - 1 / (4 * m ^ 2)) ∧ Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ 1 ∧
    factor.lo = factor.hi ∧ 1 / Real.sqrt (1 - 1 / (4 * m ^ 2)) ≤ factor.loVal ∧
    1 < s0 + s2 - 724 / 1000 ∧
    alpha.lo = alpha.hi ∧ 0 ≤ alpha.loVal ∧
    alpha.loVal ≤ Real.sqrt (1 - 1 / (s0 + s2 - 724 / 1000) ^ 2) ^ 2 / 6 ∧
    lowerB.lo = lowerB.hi ∧
    lowerB.loVal ≤ 2 * Real.sqrt (1 - 1 / (s0 + s2 - 724 / 1000) ^ 2) / Real.pi := by
  unfold setAnglesClip at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨F, l0', a0'⟩, hsa, h⟩ := h
  obtain ⟨hm2, hIm0, hIm1, -, -, -, -, -, hfpt, hfI⟩ := sr2IvB_setAngles hsa s0 s2 hs0 hs2 m hm
  simp only [Option.pure_def, Bool.not_eq_true', decide_eq_false_iff_not] at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨q, hq, r, hr, LB, hLB, rfl, rfl, rfl⟩ := h
  have hT := sr2IvB_T
  have hcut : cutI.mem ((724 : ℤ) / (1000 : ℤ) : ℝ) := sr2IvB_mem_ofQ (by norm_num)
  push_cast at hcut
  have hsp : (sub (add box.s0 box.s2) cutI).mem (s0 + s2 - 724 / 1000) :=
    mem_sub (mem_add hs0 hs2) hcut
  set Sg := s0 + s2 - 724 / 1000 with hSgd
  have hSg1 : 1 < Sg := by
    have h1 : ((srTick : ℤ) : ℝ) < ((sub (add box.s0 box.s2) cutI).lo : ℝ) := by exact_mod_cast hc
    have h2 := hsp.1
    have h3 : (0 : ℝ) < (srTick : ℝ) := hT
    by_contra hcon; push Not at hcon
    nlinarith
  have hq' := (mem_div (sr2IvB_mem_ofI 1) (mem_sq hsp) hq).2
  push_cast at hq'
  obtain ⟨-, hr'⟩ := mem_sqrt (sr2IvB_mem_isub 1 hq') hr
  push_cast at hr'
  set Ip := Real.sqrt (1 - 1 / Sg ^ 2) with hIp
  set jv := r.loVal with hjv
  have hj : (lower r).mem jv := sr2IvB_lower_mem r
  have hjI : jv ≤ Ip := sr2IvB_loVal_le hr'
  have hrlo : 0 ≤ r.lo := by
    unfold SrIval.sqrt at hr
    split_ifs at hr
    cases hr
    positivity
  have hj0 : 0 ≤ jv := div_nonneg (by exact_mod_cast hrlo) hT.le
  have hLB' := (mem_div (mem_mulInt (n := 2) hj) mem_piHi hLB).2
  push_cast at hLB'
  have hal := sr2IvB_mem_divN (b := 6) (by norm_num) (mem_sq hj)
  push_cast at hal
  refine ⟨hm2, hIm0, hIm1, hfpt, hfI, hSg1, rfl, ?_, ?_, rfl, ?_⟩
  · have hsq : 0 ≤ (SrIval.sq (lower r)).lo := by
      unfold SrIval.sq; rw [if_pos (by simp only [lower]; exact hrlo)]
      unfold SrIval.mul; rw [if_pos (by simp only [lower]; exact ⟨hrlo, hrlo⟩)]
      simp only [lower, srFloorDiv]
      exact Int.ediv_nonneg (mul_nonneg hrlo hrlo) srTick_pos.le
    have : 0 ≤ (lower (divN (SrIval.sq (lower r)) 6)).lo := by
      simp only [lower, divN, srFloorDiv]; exact Int.ediv_nonneg hsq (by norm_num)
    exact div_nonneg (by exact_mod_cast this) hT.le
  · have h1 := sr2IvB_lower_le hal
    have : jv ^ 2 ≤ Ip ^ 2 := pow_le_pow_left₀ hj0 hjI 2
    linarith
  · have h1 := sr2IvB_lower_le hLB'
    have h2 : 2 * jv / (22 / 7) ≤ 2 * jv / Real.pi :=
      div_le_div_of_nonneg_left (by linarith) Real.pi_pos pi_lt_22_div_7.le
    have h3 : 2 * jv / Real.pi ≤ 2 * Ip / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    linarith

/-! ## `mkPath` -/

theorem sr2IvB_mapM_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ x ∈ l, ∃ y ∈ l', f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨z, hz, hfz⟩ := sr2IvB_mapM_mem f l ys hys x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

/-- The raw content of `mkPath … = some p`. -/
theorem sr2IvB_mkPath_raw {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p) :
    ∃ ends : List (ℤ × ℤ),
    div box.hd0 box.B0 = some p.H.i0 ∧ div box.hd1 box.B1 = some p.H.i1 ∧
    div box.hd2 box.B2 = some p.H.i2 ∧ div (mulInt sign box.pd0) box.B0 = some p.P.i0 ∧
    div (mulInt sign box.pd1) box.B1 = some p.P.i1 ∧ div (mulInt sign box.pd2) box.B2 = some p.P.i2 ∧
    setAnglesK clip box = some (p.factor, p.lowerB, p.alpha) ∧
    p.box = box ∧ p.sign = sign ∧ p.step = step ∧ p.slope = slope ∧ p.aux = aux ∧
    p.verts = pts.map (sr2IvVert p.H p.P step slope) ∧
    p.base = ⟨add box.B0 (mul (mulInt sign step) box.pd0), add box.B1 (mul (mulInt sign step) box.pd1),
      add box.B2 (mul (mulInt sign step) box.pd2)⟩ ∧
    p.left = pt (ends.foldl (fun m e => min m e.1) 0) ∧
    p.right = pt (ends.foldl (fun m e => max m e.2) 0) ∧
    (∀ x ∈ p.verts, ∃ y ∈ ends,
      0 < (add box.h (mul (mul box.C (posMaxL [p.H.i0, p.H.i1, p.H.i2])) x.Z)).lo ∧
      0 < (sub box.h (mul (mul box.C (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2])) x.Z)).lo ∧
      ∃ lo hi : SrIval,
        div (mul box.C (sub x.T (mul (posMaxL [p.H.i0, p.H.i1, p.H.i2]) x.A)))
          (add box.h (mul (mul box.C (posMaxL [p.H.i0, p.H.i1, p.H.i2])) x.Z)) = some lo ∧
        div (mul box.C (add x.T (mul (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]) x.A)))
          (sub box.h (mul (mul box.C (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2])) x.Z)) = some hi ∧
        y = (lo.lo, hi.hi)) ∧
    (weightsOf p.base box.hd box.pd sign slope p.left).allPos = true ∧
    0 < (add step (mul p.left slope)).lo ∧
    (weightsOf p.base box.hd box.pd sign slope p.right).allPos = true ∧
    0 < (add step (mul p.right slope)).lo := by
  unfold mkPath at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Option.bind_eq_some_iff] at h
  obtain ⟨H0, hH0, H1, hH1, H2, hH2, P0, hP0, P1, hP1, P2, hP2, ends, hends, h⟩ := h
  split_ifs at h with hc
  simp only [not_or, not_not, Bool.not_eq_false] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  obtain ⟨sa, hsa, h⟩ := Option.bind_eq_some_iff.mp h
  have hp := (Option.some.inj h).symm
  subst hp
  refine ⟨ends, hH0, hH1, hH2, hP0, hP1, hP2, hsa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, c1, c2, c3, c4⟩
  intro x hx
  obtain ⟨y, hy, hfy⟩ := sr2IvB_mapM_mem _ _ ends hends x hx
  refine ⟨y, hy, ?_⟩
  split_ifs at hfy with hw
  simp only [not_or, not_not] at hw
  obtain ⟨lo, hlo, hfy⟩ := Option.bind_eq_some_iff.mp hfy
  obtain ⟨hi, hhi, hfy⟩ := Option.bind_eq_some_iff.mp hfy
  exact ⟨hw.1, hw.2, lo, hi, hlo, hhi, (Option.some.inj hfy).symm⟩

/-! ## Semantics of `mkPath` -/

private theorem sr2IvB_foldl_min_le_init (l : List (ℤ × ℤ)) (m : ℤ) :
    l.foldl (fun m e => min m e.1) m ≤ m := by
  induction l generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (ih _).trans (min_le_left _ _)

private theorem sr2IvB_foldl_min_le_mem (l : List (ℤ × ℤ)) (m : ℤ) {y : ℤ × ℤ} (hy : y ∈ l) :
    l.foldl (fun m e => min m e.1) m ≤ y.1 := by
  induction l generalizing m with
  | nil => simp at hy
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact (sr2IvB_foldl_min_le_init _ _).trans (min_le_right _ _)
    · exact ih _ h

private theorem sr2IvB_foldl_max_ge_init (l : List (ℤ × ℤ)) (m : ℤ) :
    m ≤ l.foldl (fun m e => max m e.2) m := by
  induction l generalizing m with
  | nil => simp
  | cons J l ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)

private theorem sr2IvB_foldl_max_ge_mem (l : List (ℤ × ℤ)) (m : ℤ) {y : ℤ × ℤ} (hy : y ∈ l) :
    y.2 ≤ l.foldl (fun m e => max m e.2) m := by
  induction l generalizing m with
  | nil => simp at hy
  | cons K l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact (le_max_right _ _).trans (sr2IvB_foldl_max_ge_init _ _)
    · exact ih _ h

theorem sr2IvB_forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {ls : List β}, List.Forall₂ R l ls → ∀ x ∈ ls, ∃ X ∈ l, R X x
  | _, _, List.Forall₂.nil, _, hx => by simp at hx
  | _, _, List.Forall₂.cons (a := a) h1 h2, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨X, hX, hR⟩ := sr2IvB_forall₂_mem_right h2 x hx
      exact ⟨X, List.mem_cons_of_mem _ hX, hR⟩

theorem sr2IvB_dot3 {X Q : V3} {x q : Fin 3 → ℝ} (hx : sr2DSmem X x) (hq : sr2DSmem Q q) :
    (dot3 X Q).mem (sr2Dot q x) := by
  have := mem_add (mem_add (mem_mul hx.1 hq.1) (mem_mul hx.2.1 hq.2.1)) (mem_mul hx.2.2 hq.2.2)
  rw [show sr2Dot q x = x 0 * q 0 + x 1 * q 1 + x 2 * q 2 by simp only [sr2Dot]; ring]
  exact this

theorem sr2IvB_sum3 {X : V3} {x : Fin 3 → ℝ} (hx : sr2DSmem X x) :
    (sum3 X).mem (x 0 + x 1 + x 2) := mem_add (mem_add hx.1 hx.2.1) hx.2.2

/-- The real vertex triple `(A, Z, T)`. -/
noncomputable def sr2IvB_vr (H P : Fin 3 → ℝ) (u0 lam : ℝ) (x : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  (sr2IvA P u0 x, sr2IvZ H P lam x, sr2Dot H x)

theorem sr2IvB_vert {HI PI : V3} {step slope : SrIval} {X : V3} {H P x : Fin 3 → ℝ} {u0 lam : ℝ}
    (hH : sr2DSmem HI H) (hP : sr2DSmem PI P) (hu0 : step.mem u0) (hlam : slope.mem lam)
    (hx : sr2DSmem X x) :
    (sr2IvVert HI PI step slope X).U.mem (sr2Dot P x) ∧
    sr2IvA_vertMem (sr2IvVert HI PI step slope X) (sr2IvB_vr H P u0 lam x) := by
  have hU := sr2IvB_dot3 hx hP
  have hT := sr2IvB_dot3 hx hH
  refine ⟨hU, mem_add (sr2IvB_sum3 hx) (mem_mul hu0 hU), mem_add hT (mem_mul hlam hU), hT⟩

/-- **Structure of `mkPath`.** -/
theorem sr2IvB_mkPath_basic {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p) :
    p.box = box ∧ p.sign = sign ∧ p.step = step ∧ p.slope = slope ∧ p.aux = aux ∧
    setAnglesK clip box = some (p.factor, p.lowerB, p.alpha) ∧
    p.verts = pts.map (sr2IvVert p.H p.P step slope) ∧
    p.left.lo = p.left.hi ∧ p.right.lo = p.right.hi ∧ p.left.loVal ≤ 0 ∧ 0 ≤ p.right.loVal := by
  obtain ⟨ends, -, -, -, -, -, -, hsa, hb, hs, hst, hsl, hax, hv, -, hl, hr, -⟩ :=
    sr2IvB_mkPath_raw h
  refine ⟨hb, hs, hst, hsl, hax, hsa, hv, by rw [hl]; rfl, by rw [hr]; rfl, ?_, ?_⟩
  · have : p.left.lo ≤ 0 := by rw [hl]; exact sr2IvB_foldl_min_le_init ends 0
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) sr2IvB_T.le
  · have : 0 ≤ p.right.lo := by rw [hr]; exact sr2IvB_foldl_max_ge_init ends 0
    exact div_nonneg (by exact_mod_cast this) sr2IvB_T.le

/-- **`H`, `P` and the base masses of `mkPath`.** -/
theorem sr2IvB_mkPath_HP {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (B hd pd : Fin 3 → ℝ) (hB : sr2DSmem box.B B) (hhd : sr2DSmem box.hd hd)
    (hpd : sr2DSmem box.pd pd) (u0 : ℝ) (hu0 : step.mem u0) :
    sr2DSmem p.H (fun i => hd i / B i) ∧ sr2DSmem p.P (fun i => (sign : ℝ) * pd i / B i) ∧
    (∀ i, 0 < B i) ∧ sr2DSmem p.base (fun i => B i + (sign : ℝ) * u0 * pd i) := by
  obtain ⟨ends, h0, h1, h2, q0, q1, q2, -, -, -, -, -, -, -, hbase, -⟩ := sr2IvB_mkPath_raw h
  obtain ⟨b0, b1, b2⟩ := hB
  have hk := mem_mulInt (n := sign) hu0
  refine ⟨⟨(mem_div hhd.1 b0 h0).2, (mem_div hhd.2.1 b1 h1).2, (mem_div hhd.2.2 b2 h2).2⟩,
    ⟨(mem_div (mem_mulInt hpd.1) b0 q0).2, (mem_div (mem_mulInt hpd.2.1) b1 q1).2,
      (mem_div (mem_mulInt hpd.2.2) b2 q2).2⟩, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [(mem_div hhd.1 b0 h0).1, (mem_div hhd.2.1 b1 h1).1, (mem_div hhd.2.2 b2 h2).1]
  · rw [hbase]
    exact ⟨mem_add b0 (mem_mul hk hpd.1), mem_add b1 (mem_mul hk hpd.2.1),
      mem_add b2 (mem_mul hk hpd.2.2)⟩

/-- **The vertex data of `mkPath`** in the form of `sr2IvA_vertMem`. -/
theorem sr2IvB_mkPath_verts {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam : ℝ)
    (hu0 : step.mem u0) (hlam : slope.mem lam) (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) :
    List.Forall₂ sr2IvA_vertMem p.verts (xs.map (sr2IvB_vr H P u0 lam)) := by
  rw [(sr2IvB_mkPath_basic h).2.2.2.2.2.2.1, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hxs.imp fun X x hx => (sr2IvB_vert hH hP hu0 hlam hx).2

/-- The `v₋` test functional is linear in the vertex. -/
theorem sr2IvB_vminus_lin (H P x : Fin 3 → ℝ) (u0 lam C M v hh : ℝ) :
    hh * v + C * (-sr2Dot H x + M * (sr2IvA P u0 x + v * sr2IvZ H P lam x)) =
      hh * v + sr2Dot (fun i => C * (-H i + M * (1 + u0 * P i + v * (H i + lam * P i)))) x := by
  simp only [sr2Dot, sr2IvA, sr2IvZ]; ring

theorem sr2IvB_vplus_lin (H P x : Fin 3 → ℝ) (u0 lam C r v hh : ℝ) :
    hh * v - C * (sr2Dot H x + r * (sr2IvA P u0 x + v * sr2IvZ H P lam x)) =
      hh * v - sr2Dot (fun i => C * (H i + r * (1 + u0 * P i + v * (H i + lam * P i)))) x := by
  simp only [sr2Dot, sr2IvA, sr2IvZ]; ring

/-- **The `v₋` vertex test** (cap.md §3, `sr2Perp_minus`): at `v = left`, with
`M = max(0, max_i H_i)` (the point `posMaxL`), for every real vertex and every hull point. -/
theorem sr2IvB_mkPath_vminus {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam C hh : ℝ)
    (hu0 : step.mem u0) (hlam : slope.mem lam) (hC : box.C.mem C) (hhh : box.h.mem hh)
    (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) :
    0 ≤ (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal ∧
    (∀ i, H i ≤ (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal) ∧
    (∀ x, sr2IvHull xs x →
      hh * p.left.loVal + C * (-sr2Dot H x + (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal *
        (sr2IvA P u0 x + p.left.loVal * sr2IvZ H P lam x)) ≤ 0) := by
  obtain ⟨ends, -, -, -, -, -, -, -, -, -, -, -, -, hv, -, hl, -, hends, -⟩ := sr2IvB_mkPath_raw h
  set M := (posMaxL [p.H.i0, p.H.i1, p.H.i2]).loVal with hMd
  have hM : (posMaxL [p.H.i0, p.H.i1, p.H.i2]).mem M := sr2IvB_mem_loVal rfl
  refine ⟨sr2IvB_posMaxL_nonneg _, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [sr2IvB_posMaxL_ge (by simp) hH.1, sr2IvB_posMaxL_ge (by simp) hH.2.1,
      sr2IvB_posMaxL_ge (by simp) hH.2.2]
  intro x hx
  rw [sr2IvB_vminus_lin]
  have key : ∀ y ∈ xs, sr2Dot (fun i => C * (-H i + M * (1 + u0 * P i +
      p.left.loVal * (H i + lam * P i)))) y ≤ -(hh * p.left.loVal) := by
    intro y hy
    obtain ⟨X, hX, hXy⟩ := sr2IvB_forall₂_mem_right hxs y hy
    have hvt : sr2IvVert p.H p.P step slope X ∈ p.verts := by
      rw [hv]; exact List.mem_map.mpr ⟨X, hX, rfl⟩
    obtain ⟨e, he, hw, -, lo, hi, hlo, -, rfl⟩ := hends _ hvt
    obtain ⟨-, hA, hZ, hT⟩ := sr2IvB_vert hH hP hu0 hlam hXy
    simp only [sr2IvB_vr] at hA hZ hT
    obtain ⟨hden, hrat⟩ := mem_div (mem_mul hC (mem_sub hT (mem_mul hM hA)))
      (mem_add hhh (mem_mul (mem_mul hC hM) hZ)) hlo
    have hle : p.left.loVal ≤ C * (sr2Dot H y - M * sr2IvA P u0 y) /
        (hh + C * M * sr2IvZ H P lam y) := by
      have h1 : (p.left.lo : ℝ) ≤ lo.lo := by
        rw [hl]; exact_mod_cast sr2IvB_foldl_min_le_mem ends 0 he
      exact sr2IvB_le_of_tick (by rw [sr2IvB_loVal_mul]; exact h1) hrat.1
    have := sr2Vminus_test hden hle
    rw [sr2IvB_vminus_lin] at this
    linarith
  have := hx _ _ key
  linarith

/-- **The `v₊` vertex test** (`sr2Perp_plus`): at `v = right`, with `r = max(0, max_i(−H_i))`. -/
theorem sr2IvB_mkPath_vplus {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam C hh : ℝ)
    (hu0 : step.mem u0) (hlam : slope.mem lam) (hC : box.C.mem C) (hhh : box.h.mem hh)
    (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) :
    0 ≤ (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal ∧
    (∀ i, -H i ≤ (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal) ∧
    (∀ x, sr2IvHull xs x →
      0 ≤ hh * p.right.loVal - C * (sr2Dot H x + (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal *
        (sr2IvA P u0 x + p.right.loVal * sr2IvZ H P lam x))) := by
  obtain ⟨ends, -, -, -, -, -, -, -, -, -, -, -, -, hv, -, -, hr, hends, -⟩ := sr2IvB_mkPath_raw h
  set r := (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).loVal with hrd
  have hrm : (posMaxL [neg p.H.i0, neg p.H.i1, neg p.H.i2]).mem r := sr2IvB_mem_loVal rfl
  refine ⟨sr2IvB_posMaxL_nonneg _, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [sr2IvB_posMaxL_ge (by simp) (mem_neg hH.1), sr2IvB_posMaxL_ge (by simp) (mem_neg hH.2.1),
      sr2IvB_posMaxL_ge (by simp) (mem_neg hH.2.2)]
  intro x hx
  rw [sr2IvB_vplus_lin]
  have key : ∀ y ∈ xs, sr2Dot (fun i => C * (H i + r * (1 + u0 * P i +
      p.right.loVal * (H i + lam * P i)))) y ≤ hh * p.right.loVal := by
    intro y hy
    obtain ⟨X, hX, hXy⟩ := sr2IvB_forall₂_mem_right hxs y hy
    have hvt : sr2IvVert p.H p.P step slope X ∈ p.verts := by
      rw [hv]; exact List.mem_map.mpr ⟨X, hX, rfl⟩
    obtain ⟨e, he, -, hw, lo, hi, -, hhi, rfl⟩ := hends _ hvt
    obtain ⟨-, hA, hZ, hT⟩ := sr2IvB_vert hH hP hu0 hlam hXy
    simp only [sr2IvB_vr] at hA hZ hT
    obtain ⟨hden, hrat⟩ := mem_div (mem_mul hC (mem_add hT (mem_mul hrm hA)))
      (mem_sub hhh (mem_mul (mem_mul hC hrm) hZ)) hhi
    have hle : C * (sr2Dot H y + r * sr2IvA P u0 y) / (hh - C * r * sr2IvZ H P lam y) ≤
        p.right.loVal := by
      have h1 : (hi.hi : ℝ) ≤ p.right.lo := by
        rw [hr]; exact_mod_cast sr2IvB_foldl_max_ge_mem ends 0 he
      exact sr2IvB_le_of_tick hrat.2 (by rw [sr2IvB_loVal_mul]; exact h1)
    have := sr2Vplus_test hden hle
    rw [sr2IvB_vplus_lin] at this
    linarith
  have := hx _ _ key
  linarith

/-- An affine function positive at both ends is positive in between. -/
theorem sr2IvB_affine_pos {a b c v w : ℝ} (ha : 0 < a + b * v) (hb : 0 < a + b * w)
    (hc0 : v ≤ c) (hc1 : c ≤ w) : 0 < a + b * c := by
  rcases le_total 0 b with h | h
  · nlinarith
  · nlinarith

/-- **Positivity on `[left, right]`** (`okEnd`): `u(v) = u₀ + vλ > 0` and the scaled masses
`N(v) = sr2IvA_N base hd pd sign λ v > 0`, `base_i = B_i + sign·u₀·pd_i`. -/
theorem sr2IvB_mkPath_pos {box : Box} {pts : List V3} {sign : ℤ} {step slope : SrIval}
    {aux : Option SrIval} {clip : Bool} {p : Path}
    (h : mkPath box pts sign step slope aux clip = some p)
    (B hd pd : Fin 3 → ℝ) (hB : sr2DSmem box.B B) (hhd : sr2DSmem box.hd hd)
    (hpd : sr2DSmem box.pd pd) (u0 lam : ℝ) (hu0 : step.mem u0) (hlam : slope.mem lam)
    (v : ℝ) (hv0 : p.left.loVal ≤ v) (hv1 : v ≤ p.right.loVal) :
    0 < u0 + v * lam ∧
    ∀ i, 0 < sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam v i := by
  obtain ⟨ends, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w0, r0, w1, r1⟩ :=
    sr2IvB_mkPath_raw h
  have hbase := (sr2IvB_mkPath_HP h B hd pd hB hhd hpd u0 hu0).2.2.2
  have hb := (sr2IvB_mkPath_basic h)
  have hL : p.left.mem p.left.loVal := sr2IvB_mem_loVal hb.2.2.2.2.2.2.2.1
  have hR : p.right.mem p.right.loVal := sr2IvB_mem_loVal hb.2.2.2.2.2.2.2.2.1
  have rL := pos_of_lo_pos (mem_add hu0 (mem_mul hL hlam)) r0
  have rR := pos_of_lo_pos (mem_add hu0 (mem_mul hR hlam)) r1
  have nL := sr2IvA_weights_mem (sign := sign) hbase hhd hpd hlam hL
  have nR := sr2IvA_weights_mem (sign := sign) hbase hhd hpd hlam hR
  simp only [V3.allPos, Bool.and_eq_true, decide_eq_true_eq] at w0 w1
  refine ⟨?_, ?_⟩
  · have e : ∀ t, u0 + t * lam = u0 + lam * t := fun t => by ring
    rw [e] at rL rR ⊢
    exact sr2IvB_affine_pos rL rR hv0 hv1
  · have e : ∀ i t, sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam t i =
        (B i + (sign : ℝ) * u0 * pd i) + (hd i + (sign : ℝ) * lam * pd i) * t := by
      intro i t; simp only [sr2IvA_N]; ring
    intro i
    have pL : 0 < sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam p.left.loVal i := by
      fin_cases i
      exacts [pos_of_lo_pos nL.1 w0.1.1, pos_of_lo_pos nL.2.1 w0.1.2, pos_of_lo_pos nL.2.2 w0.2]
    have pR : 0 < sr2IvA_N (fun i => B i + (sign : ℝ) * u0 * pd i) hd pd sign lam p.right.loVal i := by
      fin_cases i
      exacts [pos_of_lo_pos nR.1 w1.1.1, pos_of_lo_pos nR.2.1 w1.1.2, pos_of_lo_pos nR.2.2 w1.2]
    rw [e] at pL pR ⊢
    exact sr2IvB_affine_pos pL pR hv0 hv1

end Sr2IvBPath

end Modular
end APSPResearch
