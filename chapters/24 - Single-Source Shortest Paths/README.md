# Chapter 24 — Single-Source Shortest Paths

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §24.1 Bellman–Ford | Executable in-place scans and indexed refinement, exact distances and reachability, reachable negative-cycle detection and certificates, affected vertices, early stopping, and the chapter's predecessor trace. |
| §24.2 DAG shortest paths | Indexed relaxation in supplied topological order, shortest-path predecessors, longest paths, PERT scheduling, and path counting. |
| §24.3 Dijkstra | Verified scan-based and indexed implementations, actual predecessor trees, certificate checking, and bounded-priority and reliability variants. |
| §24.4 Difference constraints | Feasibility iff there is no negative closed walk, classic super-source and zero-initialized solvers, span and sum properties, and elimination and LP exercises. |
| §24.5 Relaxation properties | Finite triangle and subpath properties, unreachable labels, unbounded negative-cycle descendants, and a negative closed-walk witness for a strict predecessor write to the source. |
| 24-1 and 24-2 | Yen's exact scan bound and longest nesting chains. |
| 24-3 Arbitrage | Exact logarithmic reduction and executable rational detection and witness checks. |
| 24-4 Scaling | Binary prefix weights, reweighting, and a verified Bellman–Ford reference stage. |
| 24-5 Minimum mean cycle | Exact-length dynamic programming, the executable min–max expression, a verified indexed table, and the zero-cycle normalization certificate. |
| 24-6 Bitonic paths | Correctness of four sorted relaxation sweeps under the promised rotated-peak path order. |

Costs count the graph operations specified by each model. The scaling reference uses Bellman–Ford rather than an end-to-end linear bucket stage. The general proof equating Karp's min–max expression with the minimum cycle mean remains open. Section 24.5's generic arbitrary-relaxation predecessor-tree invariant is separate from the verified algorithm-specific predecessor checks.

Run from this directory in the repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
