/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapK of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKFastEq
import Submission.Egret.ModSr2CapKBoxEq
import Submission.Egret.ModSr2CapKSetupEq
set_option maxHeartbeats 1800000

/-! # CapK: kernel-fast cap checkers (umbrella)

Generic over the data:
* `CapK.GroupRec.okK_eq : GroupRec.okK = GroupRec.ok` (fast setup `kmkPath` + fast leaves);
* `CapK.GroupRec.okF_eq : GroupRec.okF = GroupRec.ok` (reference setup + fast leaves; superseded);
* `CapK.NodeRec.boxOKH_eq : NodeRec.boxOKH = NodeRec.boxOK`.
A data shard `((l.drop i).take n).all (GroupRec.ok st) = true` is proved by
`rw [← CapK.GroupRec.okK_eq]; decide +kernel` (boxes: `rw [← CapK.NodeRec.boxOKH_eq]; decide +kernel`);
the statement is unchanged. -/
