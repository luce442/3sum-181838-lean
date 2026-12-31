# Credits and changes

## Source and modifications

The immediate source is [Joseph Bebel’s 3sum-egret-transfer](https://github.com/josephbebel/3sum-egret-transfer/tree/dbba2b556222d784632faf652b020c89a65c78e5) at `dbba2b556222d784632faf652b020c89a65c78e5` ([Big O Speedrun #449](https://github.com/bigospeedrun/verifier/issues/449)). Bebel contributed the Egret geometric bound and its integration into the 3SUM proof. The [original README](https://github.com/josephbebel/3sum-egret-transfer/blob/dbba2b556222d784632faf652b020c89a65c78e5/README.md) describes that version’s exponent and checks.

**1.81838 development** — [@luce442](https://github.com/luce442), with OpenAI Codex assistance in the Lean formalization, verification and documentation.

Compared with the pinned source, this version retains 1,129 Lean files unchanged, replaces [the entry point](Submission.lean) and adds 60 modules under `Submission/MinPlusLocal/`. The additions include adaptations of earlier work. Their scope includes the Min-Plus development, a corrected variance estimate, a checked geometric certificate, adjusted cost bounds and the [3SUM decision proof](Submission/MinPlusLocal/ThreeSum38.lean). The last file adapts the joint-query arguments in `Submission/Joint/FinalParams.lean` and `Submission/Joint/Final.lean`. The entry point exports only the claimed bound.

The README and verification notes describe this version. The [inherited NOTICE](NOTICE) and [Sam Williams’s earlier README](UPSTREAM.md) remain intact for attribution. References in those files to previous exponents, scripts or verification results concern their respective versions. The earlier proof’s verification receipts are excluded.

## Earlier work

- **Sam Williams** supplied the [#436 3SUM proof](https://github.com/bigospeedrun/verifier/issues/436) on which Bebel built. **Tao He** developed the compressed tensor construction. **Max Petersen** contributed the word-RAM compiler and 3SUM modules.
- **Luka Spinoti**, **Jerry Jiaheng Chen** and **Rasmus Østergaard** developed earlier improvements to the schedule, row distribution and geometric certificates.
- **Yilin Liu** developed the site-permutation and local-table framework in [Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals](https://hexagonmath.org/pdf/2612.02029v1).
- **OpenAI** contributed the OAI Lean libraries used in the inherited proof, including the spectral geometry modules.
- **Anthropic, PBC** formalized the [word-RAM statement](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean), based on the paper by **Josh Alman** and **Virginia Vassilevska Williams**.

**Chang Xu (@LamKappa)** is credited separately for the stronger [1.8158 result](https://github.com/bigospeedrun/verifier/issues/456). This development follows the Bebel source identified above.

## Licenses

The 1.81838 changes are released under the [Apache License, Version 2.0](LICENSE). Inherited copyrights and source notices remain in the files. The [3SUM base license](LICENSE-3SUM), [OAI license](Submission/OAI/LICENSE), [Egret OAISpec license](Submission/Egret/OAISpec/LICENSE) and [upstream NOTICE](NOTICE) are preserved. The [Anthropic license](licenses/anthropic-3sum-apsp/LICENSE) and [notice](licenses/anthropic-3sum-apsp/NOTICE) accompany the statement and inherited library files.
