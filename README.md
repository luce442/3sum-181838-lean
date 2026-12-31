# Deterministic integer 3SUM in O(n^1.81838)

This Lean 4 proof decides whether three **distinct positions** in a list of integers sum to zero. The time exponent is exactly `90919/50000 = 1.81838`.

For each fixed natural number κ, one deterministic word-RAM program handles all inputs of length n with absolute values at most n^κ. It works for every word width W ≥ b(⌊log₂ n⌋ + 1), where b may depend on κ.

## Theorem

[`Submission.lean`](Submission.lean) exports the following result against the [unchanged 3SUM statement](Submission/EndStatement.lean).

```lean
theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((90919 : Rat) / 50000) :=
  MinPlus38.threeSum
```

## Proof outline

This version builds on [Joseph Bebel’s Egret transfer](https://github.com/josephbebel/3sum-egret-transfer/tree/dbba2b556222d784632faf652b020c89a65c78e5) and the earlier 3SUM construction. The 1.81838 development by [@luce442](https://github.com/luce442), with assistance from OpenAI Codex, adapts the cost analysis from a Min-Plus convolution project to the decision problem.

1. [The geometric estimate](Submission/MinPlusLocal/Domain38.lean) uses a piecewise quadratic correction to the three-point variance bound. Lean checks the [finite cover](Submission/MinPlusLocal/Cover.lean) and [the inequalities on its regions](Submission/MinPlusLocal/RegionSound.lean).
2. [`Boost.Curve.placed38`](Submission/MinPlusLocal/Main38.lean) supplies the estimate required by the [revised cost and scheduling bounds](Submission/MinPlusLocal/Rate38.lean).
3. [`ThreeSum38.lean`](Submission/MinPlusLocal/ThreeSum38.lean) proves the decision procedure correct, bounds its running time and applies `Boost.compile`. The argument uses the joint-query construction directly. It needs no reduction from a black-box convolution theorem.

## Evidence and scope

The project’s cloud run with **Lean 4.33.1** completed 9,675 build jobs, checked the exact type and three permitted axioms, and replayed `Submission` with `leanchecker --fresh`. [Verification records and reproduction steps](VERIFICATION.md) document these checks.

[Chang Xu (@LamKappa)](https://github.com/bigospeedrun/verifier/issues/456) proved the stronger exponent **1.8158** (`9079/5000`) in a separate submission. This repository claims only **1.81838**. It makes no record claim and has no official Big O Speedrun verification receipt for this proof.

See [credits and changes](CREDITS.md), the [Apache 2.0 license](LICENSE) and the [inherited notices](NOTICE).
