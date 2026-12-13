# Chapter 23 — Minimum Spanning Trees

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §23.1 Growing a minimum spanning tree | Undirected graphs with edge identities, spanning-tree existence, path exchange, light-edge safety, and fundamental-cut optimality. |
| §23.2 Kruskal and Prim | Executable algorithms with checked minimum spanning tree guarantees for connected graphs, tie ordering, indexed union-find, bounded-weight buckets, matrix Prim, and a worked instance. Also verifies the executable new-vertex update and a divide-and-conquer counterexample. |
| 23-1 Second-best trees | Uniqueness with distinct edge weights, single-edge exchange, a checked minimum over the one-swap candidates, and a nonunique second-best example. |
| 23-2 Sparse graphs | Marked-edge contraction with optimum lifting, minimum parallel-edge retention, and quotient connectivity. |
| 23-3 Bottleneck trees | Bottleneck optimality of MSTs an exact threshold feasibility criterion, and executable threshold selection. The median-based variant has an abstract halving bound. |
| 23-4 Alternative algorithms | Executable reverse-delete and edge-acceptance variants, with reverse-delete correctness and an arbitrary-order counterexample. |

Executable algorithms use integer weights. The cut theorem also holds for arbitrary linearly ordered additive commutative groups, including the reals. Complexity bounds distinguish indexed-operation counts from the cost of the functional reference implementations.
The priority-queue running-time comparisons use abstract operation costs. The median-based bottleneck routine still needs an end-to-end optimality and implementation-time proof.

Run from this directory in the repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
