/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapCertHd of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapCheck
import Submission.Egret.ModSr2CapK
set_option maxHeartbeats 1800000

/-! Cap certificate headers (generated; do not edit).

Per tree `T` ∈ {P, F1a, F1b, F2a, F2b, F3a, F4b}: axes `cdT_ax`, settings `cdT_st`, scales
`cdT_s0..2`, literal bound bases `cdT_bs`, forms `cdT_gs`, and the once-per-tree facts
`cdT_forms`, `cdT_wf`, `cdT_cuts`. Also the bundled statement `CapTreeCert` and the chunk
lemmas used by the data files. -/

namespace APSPResearch.Modular.Sr2Cap

theorem capAll_step {α : Type} {l : List α} {p : α → Bool} {i n k : ℕ} (hk : i + n = k)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop k).all p = true) :
    (l.drop i).all p = true := by
  rw [← List.take_append_drop n (l.drop i), List.all_append, h1, List.drop_drop, hk, h2]
  rfl

theorem capAll_drop0 {α : Type} {l : List α} {p : α → Bool}
    (h : (l.drop 0).all p = true) : l.all p = true := h

theorem capAll_nil {α : Type} {l : List α} {p : α → Bool} {k : ℕ} (h : l.length ≤ k) :
    (l.drop k).all p = true := by
  rw [List.drop_eq_nil_of_le h]; rfl

/-- What the replay of one cap tree establishes: the `forms` checks, well-formed forms with
bound bases, the forms are those of `(ax, scales)`, the cut checks of `verify`, and the
tree walk with every sector group certified by `checkGroup`. -/
def CapTreeCert (ax : Axes) (st : Settings) (s0 s1 s2 : ℤ) (gs : List (ℕ × List FT))
    (skel : Node Unit) : Prop :=
  formsOK ax s0 s1 s2 = true ∧ groupsWF gs = true ∧
  (∃ bs, gs = attachB (formGroups ax s0 s1 s2) bs) ∧
  (decide (2 ≤ st.cuts.length) && st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true ∧
  walkP gs (GroupCertified st) Cone3.root skel
    (List.range (st.cuts.length - 1), List.range (st.cuts.length - 1)) 0

end APSPResearch.Modular.Sr2Cap
