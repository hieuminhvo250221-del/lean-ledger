# Lean Ledger

A Lean 4 and Mathlib case study in verified replay of signed balance changes.
A credit increases the balance and a debit decreases it. Replay rejects a
negative opening balance or the first overdraft, even when later credits
would make the closing balance positive.

## What Lean checks

| Result | Meaning |
| --- | --- |
| `replay_eq_some_iff` | Success is equivalent to a nonnegative balance at every prefix. On success, the final balance equals the opening balance plus the sum of all changes. |
| `replay_append` | Replaying a concatenated stream agrees with replaying consecutive batches. Failure in the first batch prevents replay of the second. |
| `requiredOpening_le_iff` | The backwards calculation gives the exact minimum opening balance that keeps every prefix nonnegative. |

[Replay.lean](LeanLedger/Replay.lean) defines the executable algorithm and
the independent specification over list prefixes. The proof splits prefix
length into zero and successor, then applies induction on the entry list.
[Mathlib's list sum API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/List/Basic.html)
connects the recursive implementation to the sum in the specification.

[LeanLedgerTest.lean](LeanLedgerTest.lean) checks empty input, exact depletion,
batching and a positive final sum reached via an invalid prefix.

## Reproduce

Install [Elan](https://github.com/leanprover/elan), then run from the repository root.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Algebra.Order.Group.Int
lake build
```

The toolchain and Mathlib release are pinned. The build checks both the proof
module and the examples. The project models a single ordered stream of integer
amounts in memory. It is an AI-assisted formalization study with synthetic
examples.
