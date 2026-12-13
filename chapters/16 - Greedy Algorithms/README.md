# Chapter 16 — Greedy Algorithms

This Lean 4 project accompanies Chapter 16 of *Introduction to Algorithms*, third edition.

| Material | Modules and results |
| --- | --- |
| §16.1 Activity selection | Earliest and latest greedy choices, interval dynamic programming, the weighted variant, and an optimal lecture-room partition using the Chapter 6 priority queue. |
| §16.2 Elements of the greedy strategy | Fractional and 0–1 knapsack, deterministic linear fractional selection via Chapter 9, water-stop minimization, covering with unit intervals, and the order-independent payoff. |
| §16.3 Huffman codes | Binary Huffman optimality, prefix codes, numerical examples, and full ternary trees with zero-weight padding. |
| §§16.4–16.5 Matroids and task scheduling | Matroid greedy optimality, examples and duality, optimal deadline scheduling, and an executable histogram-based feasibility test. |
| Problems 16-1 and 16-2 | Optimal coin change for the specified denominations and general coin-change dynamic programming. Nonpreemptive shortest processing time and optimal preemptive shortest remaining processing time in discrete ticks. The executable preemptive scheduler scans the active list each tick. |
| Problems 16-3 and 16-4 | Binary incidence characterization, greedy selection under the parity oracle, directed counterexamples, and optimal latest-slot assignment. |
| Problem 16-5 | Executable furthest-in-future cache management, optimal substructure, and exchange and simulation proofs of minimum misses. |

The cache planner records a bypass as eviction of the requested page. With cache capacity $k$ and $n$ requests, direct lookahead and list-based cache maintenance take $O(n(k+1)(n+k+1))$ time under unit-cost equality.

The acyclic-subgraph development uses a parity oracle. The equivalence to absence of arbitrary graph cycles and the disjoint-set scheduling implementation with its inverse-Ackermann bound are open.

Run these commands from this chapter's directory in the repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

The audit traverses the proof dependencies of all chapter modules and accepts only Lean's standard foundations.
