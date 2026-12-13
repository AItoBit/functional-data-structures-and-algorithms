# 15 · Dynamic Programming

Lean 4 formalization of Chapter 15 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

| Material | Lean development |
| --- | --- |
| §15.1 | Rod-cutting optimality, cut recovery, memoization, cut charges, counterexamples for density and limited pieces, and Fibonacci with linear work. |
| §15.2 and §15.3 | Matrix-chain minimization and maximization, split reconstruction, typed matrix multiplication, bottom-up and top-down tables, exact reference and recursion counts, greedy failure, distinct merge-sort subproblems, and the currency optimal-substructure examples. |
| §15.4 | Longest common subsequence with top-down memoization, reconstruction from lengths, one-row and two-row storage, and two algorithms for strictly increasing subsequences. |
| §15.5 | Optimal BST cost and root recovery, textbook instances, and the quadratic root-window algorithm under the Knuth monotonicity fact supplied by the chapter. |
| 15-1 | Longest weighted simple path under a supplied topological numbering, with reconstruction and a linear traversal bound. |
| 15-2 | Optimal palindromic subsequence, shared witnesses, and exact quadratic cell counts. |
| 15-3 | Quadratic bitonic-tour recurrence, equivalence to two monotone chains covering the points, and Euclidean specialization with points sorted by horizontal coordinate. |
| 15-4 | Minimum-slack layout, last-line exception, and a verified word partition. |
| 15-5 | Six-operation edit distance with executable replay, plus optimal sequence alignment. |
| 15-6 | Optimal guest list on the left-child/right-sibling company representation, with one visit per employee. |
| 15-7 and 15-8 | Labeled-path feasibility and Viterbi optimality, optimal seam carving, and an exponential family of seams. |
| 15-9 | Least-cost cutting schedule for a string, with a proof relating arbitrary cut orders to the interval DP. |
| 15-10 | Optimal pure investment strategies, concentration for fees allocated by initial capital share, and executable counterexamples for current-holdings fee allocation and a per-investment cap. |
| 15-11 and 15-12 | Optimal production and inventory plans, and optimal free-agent rosters with the budget, total cost, value, and selected players. |

## Assumptions and cost models

Work bounds count table cells, transitions, arithmetic, or the other primitive operations specified in each module. Optimality and reconstructed output are proved independently of Lean runtime. The Euclidean bitonic model assumes exact real arithmetic and unit-cost distances once coordinates have been sorted. The Euclidean specialization uses Lean reals. The generic optimizer is executable on computable weight types. Reverse topological numbering is supplied to the DAG solver.

The investment text leaves the allocation of fixed fees across simultaneous holdings underspecified. The concentration theorem uses proportional initial-capital shares. The ten-year counterexample assesses stay fees proportionally against current holdings. In that model a split can outperform every pure policy. The capped counterexample verifies failure of keeping only the best scalar intermediate holding.
