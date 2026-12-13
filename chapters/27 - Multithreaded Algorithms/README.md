# Chapter 27 · Multithreaded Algorithms

Lean 4 models dynamic multithreading using finite task precedence and structured
fork–join plans. The executable definitions evaluate functional reference
algorithms. Work and span are counts in the stated operation models.

| Source | Lean modules and results |
| --- | --- |
| §27.1 | Schedule existence, work and span laws, the greedy scheduler bound, the factor-two guarantee and slackness. Fork–join Fibonacci and an interleaved increment race. |
| §27.2 | Entrywise and block matrix multiplication, Strassen's seven products, rectangular products, and recurrences for modeled work and span. |
| §27.3 | Divide-and-conquer merge and merge sort, sortedness, permutation preservation, and the three-quarter subproblem bound. |
| Problems 27-1 and 27-4 | Balanced loop trees, exact fork count, logarithmic tree depth, reference scans and correctness of the upsweep/downsweep scan over any monoid. |
| Problems 27-2 and 27-3 | Two-phase matrix accumulation, transpose, Floyd–Warshall updates, elimination, triangular solves, and Schur-complement inverse identities. |
| Problem 27-5 | Antidiagonal stencil reference refinement and exact block-model recurrences. |
| Problem 27-6 | Expected scheduling laws under finite nonnegative weights, the speedup example, and quicksort with explicit pivot choices and a fork–join plan. |

The merge reference partitions lists by filtering. Its three-quarter bound
measures recursive input sizes. The indexed binary search, disjoint output
writes, and their textbook complexity bounds still need a refinement proof.
The elimination and inversion modules verify local identities, substitution,
and conditional block identities. Global LUP correctness and SPD closure
remain open here. The expected work and span bounds for randomized quicksort
and some exercises remain outside the checked coverage.

Run the following from this folder with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Examples.lean
```
