# Chapter 35 · Approximation Algorithms

Part of the [Lean 4 project](../../README.md), following CLRS, third edition.
The project uses Lean and Mathlib v4.19.0.

| Section | Verified development |
| --- | --- |
| 35.1 | Maximal-matching algorithm for vertex cover with a factor-2 guarantee and an indexed implementation. |
| 35.2 | Metric TSP preorder from an optimal rooted tree, its factor-2 bound, and the nonmetric Hamiltonian-cycle gap. |
| 35.3 | Executable greedy set cover, exact coverage, and the harmonic comparison guarantee. |
| 35.4 | Uniform-assignment expectation for MAX-3-SAT with three distinct variables per clause, existence of a seven-eighths assignment, and weighted vertex-cover LP rounding. |
| 35.5 | Exact subset sums, trimming, and feasible solutions with a factor of one plus epsilon for epsilon between zero and one. |
| Selected problems | First-fit packing, list scheduling with the sharper two-minus-reciprocal bound, maximum matching, and factor-2 knapsack. |

The standalone TSP reference enumerates candidate rooted trees. The proofs
separate the tour guarantee from polynomial-time construction of an optimal
rooted tree. The subset-sum proof establishes the approximation ratio.
Retained lists have a checked logarithmic target-size bound, scaled by the
reciprocal trimming parameter. Some exercise-specific
algorithms remain outside the checked coverage.

Run `lake exe cache get`, `lake build`, `lake env lean Audit.lean`, and
`lake env lean Examples.lean` from this directory.
