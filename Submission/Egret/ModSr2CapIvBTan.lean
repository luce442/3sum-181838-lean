/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvBTan of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvBBase
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part B: `tangent` (ModSr2CapIvBTan)

`sr2IvB_tangent`: `tangent box du dv pts = some (box', pts')` (cap.md §3, first masses
`m = μ + b_*(a P_* + b₁ H_*)`, `(a, b₁) = (du, dv)/1000`). With real `B_i, pd_i, hd_i` enclosed by
the box and `δ_i = a·pd_i + b₁·hd_i` (`sr2IvDel`):
* `box'` is `box` with `B` and `C` replaced; `box'.B_i` encloses `B_i + δ_i > 0`;
* `ω_i = (B_i − δ_i)/(B_i + δ_i) > 0` (`sr2IvOm`);
* `box'.C` is a point with `C + a²R + b₁²h ≤ box'.C` for every real `C ≤ box.C` (`box.C` a point),
  `R ∈ box.R`, `h ∈ box.h`;
* `pts'` encloses the vertices `x_i/ω_i` of any real vertices `x` enclosed by `pts`.
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBTan

/-- The displacement `δ_i = (du/1000)·pd_i + (dv/1000)·hd_i`. -/
noncomputable def sr2IvDel (du dv : ℤ) (pd hd : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (du : ℝ) / 1000 * pd i + (dv : ℝ) / 1000 * hd i

/-- The vertex scales `ω_i = (B_i − δ_i)/(B_i + δ_i)`. -/
noncomputable def sr2IvOm (B δ : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (B i - δ i) / (B i + δ i)

/-- `mapM` of a sound elementwise map. -/
theorem sr2IvB_mapM {α β γ δ : Type} (R : α → γ → Prop) (S : β → δ → Prop) (f : α → Option β)
    (g : γ → δ) (hf : ∀ x y xr, f x = some y → R x xr → S y (g xr)) :
    ∀ (l : List α) (l' : List β) (ls : List γ), List.Forall₂ R l ls → l.mapM f = some l' →
      List.Forall₂ S l' (ls.map g)
  | [], l', ls, hx, h => by
    cases hx; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact List.Forall₂.nil
  | x :: l, l', ls, hx, h => by
    cases hx with
    | cons hx1 hx2 =>
      rename_i xr ls'
      rw [List.mapM_cons] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨y, hy, ys, hys, rfl⟩ := h
      exact List.Forall₂.cons (hf _ _ _ hy hx1) (sr2IvB_mapM R S f g hf l ys ls' hx2 hys)

theorem sr2IvB_div3 {x : V3} {w0 w1 w2 : SrIval} {y : V3}
    (h : (do
      let a ← div x.i0 w0
      let b ← div x.i1 w1
      let c ← div x.i2 w2
      pure (⟨a, b, c⟩ : V3)) = some y)
    {xr : Fin 3 → ℝ} (hx : sr2DSmem x xr) {w : Fin 3 → ℝ} (hw0 : w0.mem (w 0)) (hw1 : w1.mem (w 1))
    (hw2 : w2.mem (w 2)) : sr2DSmem y (fun i => xr i / w i) := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨(mem_div hx.1 hw0 ha).2, (mem_div hx.2.1 hw1 hb).2, (mem_div hx.2.2 hw2 hc).2⟩

/-- **Soundness of `tangent`.** -/
theorem sr2IvB_tangent {box : Box} {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (h : tangent box du dv pts = some (box', pts'))
    (B pd hd : Fin 3 → ℝ) (hB : sr2DSmem box.B B) (hpd : sr2DSmem box.pd pd)
    (hhd : sr2DSmem box.hd hd) :
    (∃ B0 B1 B2 cap : SrIval, box' = { box with B0 := B0, B1 := B1, B2 := B2, C := cap }) ∧
    sr2DSmem box'.B (fun i => B i + sr2IvDel du dv pd hd i) ∧
    (∀ i, 0 < B i + sr2IvDel du dv pd hd i) ∧ (∀ i, 0 < sr2IvOm B (sr2IvDel du dv pd hd) i) ∧
    box'.C.lo = box'.C.hi ∧
    (box.C.lo = box.C.hi → ∀ C R hh : ℝ, C ≤ box.C.loVal → box.R.mem R → box.h.mem hh →
      C + ((du : ℝ) / 1000) ^ 2 * R + ((dv : ℝ) / 1000) ^ 2 * hh ≤ box'.C.loVal) ∧
    (∀ xs : List (Fin 3 → ℝ), sr2IvPts pts xs →
      sr2IvPts pts' (xs.map fun x i => x i / sr2IvOm B (sr2IvDel du dv pd hd) i)) := by
  have hu := sr2IvB_mem_ofQ (a := du) (b := 1000) (by norm_num)
  have hv := sr2IvB_mem_ofQ (a := dv) (b := 1000) (by norm_num)
  push_cast at hu hv
  have hd : ∀ (pI hI : SrIval) (pr hr : ℝ), pI.mem pr → hI.mem hr →
      (add (mul (ofQ du 1000) pI) (mul (ofQ dv 1000) hI)).mem
        ((du : ℝ) / 1000 * pr + (dv : ℝ) / 1000 * hr) :=
    fun _ _ _ _ hp hh => mem_add (mem_mul hu hp) (mem_mul hv hh)
  have hd0 := hd _ _ _ _ hpd.1 hhd.1
  have hd1 := hd _ _ _ _ hpd.2.1 hhd.2.1
  have hd2 := hd _ _ _ _ hpd.2.2 hhd.2.2
  have hB0 := mem_add hB.1 hd0
  have hB1 := mem_add hB.2.1 hd1
  have hB2 := mem_add hB.2.2 hd2
  have hn0 := mem_sub hB.1 hd0
  have hn1 := mem_sub hB.2.1 hd1
  have hn2 := mem_sub hB.2.2 hd2
  unfold tangent at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨w0, hw0, w1, hw1, w2, hw2, h⟩ := h
  split_ifs at h with hc
  simp only [decide_eq_false_iff_not, not_lt, not_or, not_le] at hc
  obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have pB0 := pos_of_lo_pos hB0 c0
  have pB1 := pos_of_lo_pos hB1 c1
  have pB2 := pos_of_lo_pos hB2 c2
  have mw0 := (mem_div hn0 hB0 hw0).2
  have mw1 := (mem_div hn1 hB1 hw1).2
  have mw2 := (mem_div hn2 hB2 hw2).2
  refine ⟨⟨_, _, _, _, rfl⟩, ⟨hB0, hB1, hB2⟩, ?_, ?_, rfl, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [pB0, pB1, pB2]
  · intro i; fin_cases i
    exacts [pos_of_lo_pos mw0 c3, pos_of_lo_pos mw1 c4, pos_of_lo_pos mw2 c5]
  · intro hCpt C R hh hC hR hhh
    have hcap := mem_add (mem_add (sr2IvB_mem_loVal hCpt) (mem_mul (mem_sq hu) hR))
      (mem_mul (mem_sq hv) hhh)
    have := sr2IvB_upper_ge hcap
    simp only at this ⊢
    linarith
  · intro xs hxs
    refine sr2IvB_mapM sr2DSmem sr2DSmem _ _ (fun x y xr hy hx => ?_) pts ys xs hxs hys
    exact sr2IvB_div3 hy hx mw0 mw1 mw2

end Sr2IvBTan

end Modular
end APSPResearch
