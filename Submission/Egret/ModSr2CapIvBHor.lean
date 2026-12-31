/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvBHor of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvBPath
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part B: `horizontal` (ModSr2CapIvBHor)

`sr2IvB_horizontal`: for the main path (`aux = none`), `p.horizontal [lo, hi] γ = some f` gives
the bound (4) in the form consumed by `sr2Bound4_Q` / `sr2Bound4_z`: for real `w₁ ∈ lo`,
`w₂ ∈ hi`, every `v ∈ [w₁, w₂]` and every point `x` of the hull of the real vertices,
`f ≤ L·(R − (C·max(0, U − γT + b₂(A + vZ)) + γhv)/u(v))` with `u(v) = u₀ + λv > 0`,
`b₂ = max(0, max_i(γH_i − P_i))` (the point `posMaxL`), `b₂ ≥ γH_i − P_i`.
Also `sr2IvB_horizontal_aux` for the guide: `f ≤ Z²` for `Z ∈ limit`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBHor

/-- The `b₂` interval of `horizontal`. -/
def sr2IvB_hb (p : Path) (gamma : SrIval) : SrIval :=
  posMaxL [neg (sub p.P.i0 (mul gamma p.H.i0)), neg (sub p.P.i1 (mul gamma p.H.i1)),
    neg (sub p.P.i2 (mul gamma p.H.i2))]

/-- The per-end loss of `horizontal`. -/
def sr2IvB_loss (p : Path) (b gamma V : SrIval) : Option SrIval :=
  div (add (mul p.box.C (posMaxL (p.verts.map fun x =>
      add (sub x.U (mul gamma x.T)) (mul b (add x.A (mul V x.Z))))))
    (mul (mul gamma p.box.h) V)) (p.rate V)

theorem sr2IvB_horizontal_eq (p : Path) (ends : List SrIval) (gamma : SrIval) (h : p.aux = none) :
    p.horizontal ends gamma = (ends.mapM (sr2IvB_loss p (sr2IvB_hb p gamma) gamma)).bind
      (fun ls => some (lower (mul (sub p.box.R
        (pt (ls.foldl (fun m I => max m I.hi) (ls.headD (pt 0)).hi))) p.box.L))) := by
  unfold Path.horizontal
  rw [h]
  rfl

theorem sr2IvB_hb_mem {p : Path} {gamma : SrIval} {H P : Fin 3 → ℝ} {γ : ℝ}
    (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (hγ : gamma.mem γ) :
    0 ≤ (sr2IvB_hb p gamma).loVal ∧ ∀ i, γ * H i - P i ≤ (sr2IvB_hb p gamma).loVal := by
  refine ⟨sr2IvB_posMaxL_nonneg _, ?_⟩
  have e : ∀ a b : ℝ, -(a - γ * b) = γ * b - a := fun a b => by ring
  intro i; fin_cases i
  · have := mem_neg (mem_sub hP.1 (mem_mul hγ hH.1)); rw [e] at this
    exact sr2IvB_posMaxL_ge (by simp) this
  · have := mem_neg (mem_sub hP.2.1 (mem_mul hγ hH.2.1)); rw [e] at this
    exact sr2IvB_posMaxL_ge (by simp) this
  · have := mem_neg (mem_sub hP.2.2 (mem_mul hγ hH.2.2)); rw [e] at this
    exact sr2IvB_posMaxL_ge (by simp) this

/-- The vertex functional `U − γT + b₂(A + wZ)` of (4). -/
noncomputable def sr2IvB_ell (H P : Fin 3 → ℝ) (u0 lam γ b2 w : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  sr2Dot P x - γ * sr2Dot H x + b2 * (sr2IvA P u0 x + w * sr2IvZ H P lam x)

theorem sr2IvB_ell_lin (H P : Fin 3 → ℝ) (u0 lam γ b2 w : ℝ) (x : Fin 3 → ℝ) :
    sr2IvB_ell H P u0 lam γ b2 w x =
      sr2Dot (fun i => P i - γ * H i + b2 * (1 + u0 * P i + w * (H i + lam * P i))) x := by
  simp only [sr2IvB_ell, sr2Dot, sr2IvA, sr2IvZ]; ring

theorem sr2IvB_ell_aff (H P : Fin 3 → ℝ) (u0 lam γ b2 w : ℝ) (x : Fin 3 → ℝ) :
    sr2IvB_ell H P u0 lam γ b2 w x = sr2IvB_ell H P u0 lam γ b2 0 x +
      w * (b2 * sr2IvZ H P lam x) := by
  simp only [sr2IvB_ell]; ring

/-- One end of `horizontal`. -/
theorem sr2IvB_loss_end {p : Path} {pts : List V3} {gamma V l : SrIval}
    (hverts : p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope))
    {H P : Fin 3 → ℝ} (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) {u0 lam γ hh w : ℝ}
    (hu0 : p.step.mem u0) (hlam : p.slope.mem lam) (hγ : gamma.mem γ) (hCpt : p.box.C.lo = p.box.C.hi)
    (hhh : p.box.h.mem hh) {xs : List (Fin 3 → ℝ)} (hxs : sr2IvPts pts xs)
    (hl : sr2IvB_loss p (sr2IvB_hb p gamma) gamma V = some l) (hw : V.mem w) :
    0 < u0 + lam * w ∧ ∃ S, 0 ≤ S ∧
      (∀ y ∈ xs, sr2IvB_ell H P u0 lam γ (sr2IvB_hb p gamma).loVal w y ≤ S) ∧
      p.box.C.loVal * S + γ * hh * w ≤ l.hiVal * (u0 + lam * w) := by
  set b := sr2IvB_hb p gamma
  have hb : b.mem b.loVal := sr2IvB_mem_loVal rfl
  set Sp := posMaxL (p.verts.map fun x => add (sub x.U (mul gamma x.T)) (mul b (add x.A (mul V x.Z))))
  have hS : Sp.mem Sp.loVal := sr2IvB_mem_loVal rfl
  unfold sr2IvB_loss at hl
  obtain ⟨hu, hl'⟩ := mem_div (mem_add (mem_mul (sr2IvB_mem_loVal hCpt) hS)
    (mem_mul (mem_mul hγ hhh) hw)) (mem_add hu0 (mem_mul hw hlam)) hl
  have e : u0 + w * lam = u0 + lam * w := by ring
  rw [e] at hu hl'
  refine ⟨hu, Sp.loVal, sr2IvB_posMaxL_nonneg _, ?_, ?_⟩
  · intro y hy
    obtain ⟨X, hX, hXy⟩ := sr2IvB_forall₂_mem_right hxs y hy
    obtain ⟨hU, hA, hZ, hT⟩ := sr2IvB_vert hH hP hu0 hlam hXy
    simp only [sr2IvB_vr] at hA hZ hT
    have hm := mem_add (mem_sub hU (mem_mul hγ hT)) (mem_mul hb (mem_add hA (mem_mul hw hZ)))
    refine sr2IvB_posMaxL_ge ?_ hm
    rw [hverts, List.map_map]
    exact List.mem_map.mpr ⟨X, hX, rfl⟩
  · have := sr2IvB_le_hiVal hl'
    rw [div_le_iff₀ hu] at this
    exact this

/-- **Soundness of `horizontal`** (main path, cap.md §3 (4)). -/
theorem sr2IvB_horizontal {p : Path} {pts : List V3} {lo hi gamma f : SrIval}
    (haux : p.aux = none) (h : p.horizontal [lo, hi] gamma = some f)
    (hverts : p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope))
    (H P : Fin 3 → ℝ) (hH : sr2DSmem p.H H) (hP : sr2DSmem p.P P) (u0 lam γ C hh R L : ℝ)
    (hu0 : p.step.mem u0) (hlam : p.slope.mem lam) (hγ : gamma.mem γ)
    (hCpt : p.box.C.lo = p.box.C.hi) (hC0 : 0 ≤ C) (hC : C ≤ p.box.C.loVal)
    (hhh : p.box.h.mem hh) (hR : p.box.R.mem R) (hL : p.box.L.mem L) (hL0 : 0 ≤ L)
    (xs : List (Fin 3 → ℝ)) (hxs : sr2IvPts pts xs) (w1 w2 : ℝ) (hw1 : lo.mem w1) (hw2 : hi.mem w2)
    (v : ℝ) (hv1 : w1 ≤ v) (hv2 : v ≤ w2) (x : Fin 3 → ℝ) (hx : sr2IvHull xs x) :
    0 ≤ (sr2IvB_hb p gamma).loVal ∧ (∀ i, γ * H i - P i ≤ (sr2IvB_hb p gamma).loVal) ∧
    0 < u0 + lam * v ∧
    f.loVal ≤ L * (R - (C * max 0 (sr2Dot P x - γ * sr2Dot H x + (sr2IvB_hb p gamma).loVal *
      (sr2IvA P u0 x + v * sr2IvZ H P lam x)) + γ * hh * v) / (u0 + lam * v)) := by
  obtain ⟨hb0, hbi⟩ := sr2IvB_hb_mem hH hP hγ
  set b2 := (sr2IvB_hb p gamma).loVal with hb2
  rw [sr2IvB_horizontal_eq _ _ _ haux] at h
  obtain ⟨ls, hls, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hls
  obtain ⟨l1, hl1, _, ⟨l2, hl2, _, rfl, rfl⟩, rfl⟩ := hls
  obtain ⟨hu1, S1, hS10, hS1, hE1⟩ :=
    sr2IvB_loss_end hverts hH hP hu0 hlam hγ hCpt hhh hxs hl1 hw1
  obtain ⟨hu2, S2, hS20, hS2, hE2⟩ :=
    sr2IvB_loss_end hverts hH hP hu0 hlam hγ hCpt hhh hxs hl2 hw2
  simp only [List.foldl_cons, List.foldl_nil, List.headD_cons] at hf
  set d := max (max l1.hi l1.hi) l2.hi with hd
  set D := (pt d).loVal with hD
  have hD1 : l1.hiVal ≤ D := by
    simp only [hD, loVal, hiVal, pt]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
      sr2IvB_T.le
  have hD2 : l2.hiVal ≤ D := by
    simp only [hD, loVal, hiVal, pt]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) sr2IvB_T.le
  have hfle : f.loVal ≤ (R - D) * L := by
    rw [← Option.some.inj hf]
    exact sr2IvB_lower_le (mem_mul (mem_sub hR (sr2IvB_mem_loVal rfl)) hL)
  have huv : 0 < u0 + lam * v := sr2IvB_affine_pos hu1 hu2 hv1 hv2
  -- the hull point at both ends
  have hx1 : sr2IvB_ell H P u0 lam γ b2 w1 x ≤ S1 := by
    rw [sr2IvB_ell_lin]; exact hx _ _ fun y hy => by rw [← sr2IvB_ell_lin]; exact hS1 y hy
  have hx2 : sr2IvB_ell H P u0 lam γ b2 w2 x ≤ S2 := by
    rw [sr2IvB_ell_lin]; exact hx _ _ fun y hy => by rw [← sr2IvB_ell_lin]; exact hS2 y hy
  have hE1' : p.box.C.loVal * S1 + γ * hh * w1 ≤ D * (u0 + lam * w1) :=
    hE1.trans (mul_le_mul_of_nonneg_right hD1 hu1.le)
  have hE2' : p.box.C.loVal * S2 + γ * hh * w2 ≤ D * (u0 + lam * w2) :=
    hE2.trans (mul_le_mul_of_nonneg_right hD2 hu2.le)
  have hCp0 : 0 ≤ p.box.C.loVal := hC0.trans hC
  -- the key bound `C·max(0, ℓ(v)) + γhv ≤ D·u(v)`
  have key : C * max 0 (sr2IvB_ell H P u0 lam γ b2 v x) + γ * hh * v ≤ D * (u0 + lam * v) := by
    set E0 := sr2IvB_ell H P u0 lam γ b2 0 x
    set E1 := b2 * sr2IvZ H P lam x
    have a1 := sr2IvB_ell_aff H P u0 lam γ b2 w1 x
    have a2 := sr2IvB_ell_aff H P u0 lam γ b2 w2 x
    have av := sr2IvB_ell_aff H P u0 lam γ b2 v x
    rcases eq_or_lt_of_le (hv1.trans hv2) with heq | hlt
    · have hv : v = w1 := le_antisymm (heq ▸ hv2) hv1
      subst hv
      have hm : max 0 (sr2IvB_ell H P u0 lam γ b2 v x) ≤ S1 := max_le hS10 hx1
      have := mul_le_mul hC hm (le_max_left _ _) hCp0
      linarith
    · set θ := (w2 - v) / (w2 - w1) with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hvθ : v = θ * w1 + (1 - θ) * w2 := by
        rw [hθ]; field_simp; ring
      have hEv : sr2IvB_ell H P u0 lam γ b2 v x =
          θ * sr2IvB_ell H P u0 lam γ b2 w1 x + (1 - θ) * sr2IvB_ell H P u0 lam γ b2 w2 x := by
        rw [av, a1, a2, hvθ]; ring
      have hm : max 0 (sr2IvB_ell H P u0 lam γ b2 v x) ≤ θ * S1 + (1 - θ) * S2 := by
        apply max_le (by positivity)
        rw [hEv]; nlinarith
      have h1 := mul_le_mul hC hm (le_max_left _ _) hCp0
      have h2 := mul_le_mul_of_nonneg_left hE1' hθ0
      have h3 := mul_le_mul_of_nonneg_left hE2' (by linarith : (0 : ℝ) ≤ 1 - θ)
      have e : D * (u0 + lam * v) =
          θ * (D * (u0 + lam * w1)) + (1 - θ) * (D * (u0 + lam * w2)) := by rw [hvθ]; ring
      have e2 : γ * hh * v = θ * (γ * hh * w1) + (1 - θ) * (γ * hh * w2) := by rw [hvθ]; ring
      nlinarith
  refine ⟨hb0, hbi, huv, ?_⟩
  have hq : (C * max 0 (sr2IvB_ell H P u0 lam γ b2 v x) + γ * hh * v) / (u0 + lam * v) ≤ D := by
    rw [div_le_iff₀ huv]; linarith
  simp only [sr2IvB_ell] at hq
  have := mul_le_mul_of_nonneg_left (by linarith : R - D ≤ R - (C * max 0 (sr2Dot P x -
    γ * sr2Dot H x + b2 * (sr2IvA P u0 x + v * sr2IvZ H P lam x)) + γ * hh * v) /
    (u0 + lam * v)) hL0
  linarith

/-- The guide path (`Auxiliary`): `f = lower(limit²) ≤ Z²` for every `Z ∈ limit`. -/
theorem sr2IvB_horizontal_aux {g : Path} {limit : SrIval} (haux : g.aux = some limit)
    {ends : List SrIval} {gamma f : SrIval} (h : g.horizontal ends gamma = some f) (Z : ℝ)
    (hZ : limit.mem Z) : f.loVal ≤ Z ^ 2 := by
  unfold Path.horizontal at h
  rw [haux] at h
  simp only [Option.some.injEq] at h
  rw [← h]
  exact sr2IvB_lower_le (mem_sq hZ)

end Sr2IvBHor

end Modular
end APSPResearch
