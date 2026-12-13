# Chapter 25 — All-Pairs Shortest Paths

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §25.1 Matrix products | Min-plus associativity and identity, bounded-edge walk weights, linear and repeated-square matrix recurrences, indexed matrices, path witnesses, single-source row iteration, and negative closed-walk detection and minimum-length search. |
| §25.2 Floyd–Warshall and closure | Indexed all-pairs distances, negative-cycle detection, in-place equivalence under no negative cycle, certified routes and coherent predecessor chains, transitive closure, and condensation. |
| §25.3 Johnson | Verified composition of Bellman–Ford and indexed Dijkstra, potential and failure semantics, all-pairs correctness, agreement with Floyd–Warshall, and Figure 25.2 checks. |
| 25-1 Dynamic closure | Executable edge insertion, exact updated reachability, amortized row-probe bound, and a quadratic changed-cell witness. |
| 25-2 Dense graphs | Real epsilon-density inequalities and concrete d-ary indexing and probe bounds. |

The executable shortest-path implementations use integer weights. Repeated squaring and Johnson each have a checked agreement theorem with Floyd–Warshall. The dense-graph runtime result charges priority-queue primitives. The indexed Johnson implementation uses scan-based Dijkstra. Floyd–Warshall updates predecessor links on strict improvements. An exercise counterexample shows what can happen if equal-cost updates also change those links.

Run from this directory in the repository checkout. Johnson imports parts of Chapter 24 through its sibling package.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
