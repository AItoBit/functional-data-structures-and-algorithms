# 1. The Role of Algorithms in Computing

Lean 4 companion to Chapter 1 of *Introduction to Algorithms*, third edition, by Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein. Import `Role` for the whole development.

| Source | Lean development |
| --- | --- |
| §1.1 | Input/output relations, deterministic step execution, halting and correctness, and verified sorting |
| §1.1 examples | Shortest paths, traveling-salesperson tours, longest common subsequences, dependency ordering, planar convex hulls, and the discrete Fourier transform |
| §1.1 counting | Positional subsequence counts, permutation counts, and eventual factorial dominance over fixed-base exponentials |
| §1.1 hard problems | Transfer of a polynomial cost bound along a correctness-preserving reduction with polynomial cost and output size |
| Exercises 1.1-1 to 1.1-5 | Invoice ordering, time versus space, linked-list access, shortest paths versus tours, and exact versus approximate optimization |
| §1.2 and Exercises 1.2-1 to 1.2-3 | Earliest feasible transit departure, hardware timing, eventual crossover, and both exact integer thresholds |
| Problem 1-1 | Exact largest feasible positive integer input size for all 56 cells |

## Chapter context

Correctness requires both halting and a valid output even when execution cost is ignored. Speed, memory, and other resource measures can matter independently. Linked lists support immediate head insertion but must inspect successive cells for indexing. Contiguous arrays offer direct indexing in the random-access model, while insertion at the front of a dense array may move all remaining elements.

The applications in the chapter motivate different specifications. Routing minimizes path cost. Scheduling and dependency ordering seek feasible arrangements. Sequence comparison uses common subsequences, and geometry and signal processing use the hull and transform specifications. The corresponding advanced algorithms, cryptographic and data-analysis applications, and multicore concerns are discussed as motivation here. The chapter treats their implementations and complexity elsewhere.

The timing theorems use the chapter's stipulated instruction counts and processor speeds. Under those models, insertion sort beats merge sort exactly for integer sizes 2 through 43. The first positive size where the stated quadratic model beats the exponential model is 15. With ten million inputs, the faster machine running insertion sort takes 20,000 seconds and the slower machine running merge sort takes between 1,162 and 1,163 seconds, a speedup greater than 17.

## Problem 1-1

Use microseconds for the budget `t`, a 30-day month, a 365-day year, and a century of 100 such years.

| Growth | Second | Minute | Hour | Day | Month | Year | Century |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| lg n | 2ᵗ | 2ᵗ | 2ᵗ | 2ᵗ | 2ᵗ | 2ᵗ | 2ᵗ |
| √n | t² | t² | t² | t² | t² | t² | t² |
| n | t | t | t | t | t | t | t |
| n lg n | 62,746 | 2,801,417 | 133,378,058 | 2,755,147,513 | 71,870,856,404 | 797,633,893,349 | 68,610,956,750,570 |
| n² | 1,000 | 7,745 | 60,000 | 293,938 | 1,609,968 | 5,615,692 | 56,156,922 |
| n³ | 100 | 391 | 1,532 | 4,420 | 13,736 | 31,593 | 146,645 |
| 2ⁿ | 19 | 25 | 31 | 36 | 41 | 44 | 51 |
| n! | 9 | 11 | 12 | 13 | 15 | 16 | 17 |

`capacity_spec` proves feasibility and maximality. The linearithmic row uses rational error bounds for the real logarithm. The power-of-two expressions in the logarithmic row are kept symbolic.

## Build

From this directory, with Elan installed:

```sh
lake exe cache get Mathlib.Algebra.Order.Ring.Nat Mathlib.Data.List.Nodup Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Real.Sqrt Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
```

Lean and Mathlib are pinned to v4.19.0.
