/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Egret.ModSr2CapFinalMix
import Submission.Egret.ModSr2CapBoostReal
import Submission.Egret.ModSr2CapCertS
import Submission.Egret.Bridge

namespace APSPResearch.Modular
open Sr2Cap
open Boost.Curve

theorem sr2CFS_radialOK {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel) (a : IncAxes)
    (hax : Sr2GIAxes ax a) : Sr2CFRadialOK gs st τ0 τ1 τ2 := by
  obtain ⟨hok, hwf, ⟨bs, hgs⟩, hcutsB, -⟩ := hcert
  exact fun C u hu h0 h1 h2 B hB side a' b' un hside gu gz t1 t2 hchk x hx =>
    sr2Bst_radial hwf hgs hok a hax (sr2CF_cuts_real hcutsB).1 C u hu h0 h1 h2 B hB side a' b' un
      hside gu gz t1 t2 hchk x hx

theorem good : SumGood := by
  have valid : sumAxes.Valid := by unfold IncAxes.Valid; decide +kernel
  have ha : Sr2GIAxes cdS_ax sumAxes := by norm_num [Sr2GIAxes, sumAxes, cdS_ax]
  exact sr2CF_tree_good cdS_cert sumAxes
    ⟨sr2CF_ord_good cdS_cert sumAxes ha valid,
      sr2CF_coverOK cdS_cert sumAxes ha valid (sr2CFS_radialOK cdS_cert sumAxes ha)⟩

theorem placed : Aim := placed_from_cap good
end APSPResearch.Modular
