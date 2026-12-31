# Verification of the 1.81838 decision theorem

The project ran the following checks on 31 December 2026 on Linux x86-64. The linked logs are the original outputs from the verified source archive. They document a project-run Lean check. Big O Speedrun runs its own Comparator, kernel and axiom checks, with a separate nanoda check. No official receipt or nanoda result is claimed for this version.

## What passed

| Check | Recorded result | Evidence |
| --- | --- | --- |
| Toolchain | Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` | [Version](evidence/cloud/lean-version.txt) |
| Fixed inputs | Official statement hash matched and Mathlib was pinned | [Statement](evidence/cloud/statement.txt) · [Mathlib](evidence/cloud/mathlib.txt) |
| `lake build` | 9,675 jobs completed successfully, with warnings | [Build log](evidence/cloud/build.log) |
| `lake env lean Submission.lean` | Entry point elaborated | [Entry log](evidence/cloud/entry.log) |
| `lake env lean checks/Exact.lean` | Exact target at `90919/50000`. Axioms were `propext`, `Classical.choice`, `Quot.sound` | [Type test](checks/Exact.lean) · [Output](evidence/cloud/exact.log) |
| `lake env leanchecker --fresh -v Submission` | Lean kernel replay from a fresh environment succeeded | [Replay](evidence/cloud/replay.log) · [Script exit code](evidence/cloud/verify.exit) |

The first line of the replay log comes from `leanchecker`. The [verification script](checks/verify.sh) appends the success line only after the pipeline succeeds with `pipefail` enabled. The recorded exit code of zero covers the complete script. This replay uses Lean’s own kernel.

## Integrity and provenance

- SHA-256 of the original `ThreeSum-181838-verified.zip` before preparing this repository is `361097b13117ce44a9e227e70af0d6fbb05188a2b6a5ebd1f9bd35223c68cd79`. The archive was 4,396,833 bytes. All 1,215 entries in its checksum manifest matched.
- The [statement](Submission/EndStatement.lean) matches the [verifier copy](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/challenges/3sum-apsp/EndStatement.lean) byte for byte. Its SHA-256 is `4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`.
- All nine dependency URLs and revisions in [the Lake manifest](lake-manifest.json) match [the verifier’s pins](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/profiles/anthropic-lake-manifest.json). The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`.
- All 1,190 proof sources retain their original bytes, including 221 upstream modules outside the entry point’s import graph. The two check files and the archived logs above are unchanged. Documentation and the file layout for evidence were prepared separately. The repository has its own [checksum manifest](SHA256SUMS).

## Reproduce

For a lightweight integrity check, run this from a clean checkout on Linux.

```bash
sha256sum --check --quiet SHA256SUMS
```

For a full rerun, use Git, Bash, Python 3, GNU coreutils and Elan with the [pinned Lean toolchain](lean-toolchain). Fetch the pinned dependencies first. The Mathlib cache step is optional.

```bash
export LEAN_NUM_THREADS=3
lake env lean --version
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get
bash checks/verify.sh
```

If the cache is unavailable, Lake can build the dependencies from source. The full run can take hours. It writes fresh output to `logs/`, leaving the archived evidence under `evidence/cloud/` intact.
