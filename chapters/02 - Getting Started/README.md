# 2. Getting Started

Lean 4 formalization of Chapter 2 of *Introduction to Algorithms*, third edition, by Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein. Import `GettingStarted` for the whole development.

| Source | Lean development |
| --- | --- |
| §2.1 and Exercises 2.1-1 to 2.1-4 | Stable insertion sort, prefix invariants, the worked trace, descending order, linear search, and carry-based binary addition |
| §2.2 and Exercises 2.2-1 to 2.2-4 | Weighted RAM costs, insertion best/worst/average cases, cubic growth, selection sort, linear-search inspection counts, and a fast special-case wrapper |
| §2.3 and Exercises 2.3-1 to 2.3-7 | Merge-sort trace, merge with and without sentinels, balanced recurrence, recursive insertion sort, array binary search, its limits for insertion shifts, and two-sum |
| Problem 2-1 | Hybrid insertion/merge sort, block and merge costs, and the logarithmic cutoff criterion |
| Problem 2-2 | Right-to-left bubblesort, inner and outer invariants, permutation, sortedness, and its exact comparison count |
| Problem 2-3 | Horner's descending-loop invariant, direct evaluation, and exact operation counts for Horner and naive evaluation |
| Problem 2-4 | The five sample inversions, the maximum attained by reversal, the exact insertion-shift identity, and divide-and-conquer inversion counting |

The Lean array searches use zero-based indices. The inversion-pair example uses the chapter's one-based indices. Where a functional list implements an array pseudocode operation, the properties and counts refer to the displayed algorithm and its stated abstract operations. The cost models distinguish key comparisons, array shifts, arithmetic operations, and weighted pseudocode line charges.

For Problem 2-1, the largest asymptotic cutoff class permitted by the stated cost is logarithmic. In practice, benchmark candidate cutoffs on the target implementation with representative inputs, since comparison and movement costs vary. For the average-case insertion analysis, the uniform sample space consists of permutations of distinct keys. Reversing a permutation pairs its inversions with the complementary position pairs, giving exactly `n(n − 1)/4` expected shifts.

The chapter notes provide historical context for sorting, recurrence analysis, and loop invariants.

## Build

With Elan installed, run from this directory.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.List.Lemmas Mathlib.Algebra.Order.Ring.Nat Mathlib.Data.List.Induction Mathlib.Data.List.Nodup Mathlib.Data.List.Permutation Mathlib.Data.Nat.Log Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
```

Lean and Mathlib are pinned to v4.19.0.
