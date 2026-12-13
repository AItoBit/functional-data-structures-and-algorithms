# Chapter 22 — Elementary Graph Algorithms

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §22.1 Graph representations | Adjacency lists and matrices, in-degrees, transpose, graph squaring, universal sink, duplicate and loop removal, and incidence-matrix products. |
| §22.2 Breadth-first search | Distance layers, shortest paths, parent reconstruction, and indexed visited-bit search with an edge-probe bound. Also covers bipartiteness, edge classification, and two-sweep diameter under the documented metric premise. |
| §22.3 Depth-first search | Executable traversal, white-path theorem, discovery and finishing timestamps, the parenthesis theorem, edge classification, and an exact abstract scan count. |
| §22.4 Topological sorting | Reverse finishing order for directed acyclic graphs an executable source-removal implementation, and indexed path counting on a topologically indexed DAG. |
| §22.5 Strongly connected components | Verified Kosaraju component decomposition a finite reachability-based reference, and condensation and semiconnectedness results. |
| 22-1 and 22-2 | BFS edge rules and executable DFS low-link analysis of articulation points, bridges, and blocks. |
| 22-3 | Euler-tour existence via balanced degrees and cycle splicing, and an indexed stack implementation with an independently checked output certificate. |
| 22-4 | Minimum reachable label by a DFS sweep on the transpose, with exact minimality and coverage. Vertex indices give the label order. |

The source-removal implementation uses reference scans. A separate linear-time queue refinement and the minimum-edge condensation construction are outside the verified results.

The low-link module verifies its low values. Its articulation-point, bridge and block outputs still need a full graph-theoretic correctness proof. Euler-tour existence is proved separately from completeness of the executable stack implementation. The executable stack's linear visit bound charges indexed adjacency-list operations and excludes certificate checking.

Run from this directory in the repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
