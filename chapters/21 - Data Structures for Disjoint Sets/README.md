# Chapter 21 — Data Structures for Disjoint Sets

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §21.1 Connected components | The representative-label algorithm and equivalence to undirected reachability, including the exercise edge sequence. |
| §21.2 Linked lists | Cached representatives, executable weighted union, exact representative rewrites, aggregate logarithmic credit, the quadratic unweighted example, and one-pointer list-splice variants. |
| §21.3 Forests | Executable make-set, union by rank, and path compression. The proofs cover find, partition preservation under compression, rank invariants, the exact component merge, and linear batches of finds after links. |
| §21.4 Amortized analysis | The chapter's Ackermann hierarchy, inverse, potential, path charging, and sequence bounds for both executable forests and indexed arrays. |
| 21-1 Off-line minimum | Two traversals of the key/slot matching rule, a proof their answers agree, least-key selection, and the chapter example. The union-find variant verifies valid-state execution and the representative-label merge. |
| 21-2 Depth determination | Pseudodistance accounting for path compression and rank-based grafting. |
| 21-3 Off-line LCA | Tarjan traversal, correctness for each emitted answer, and a separate indexed-forest implementation. |

The forest proofs count pointer traversals and updates in the specified abstract model. Persistent reference implementations can have additional representation costs.
The offline minimum matching proof applies to the two list traversals. End-to-end equivalence with the union-find implementation remains unverified. For offline LCA, the correctness proof applies to the component-list traversal. The finish-order model emits once per pair when each endpoint appears and nodes finish once. Connecting those trace premises to every executable traversal and proving refinement to the indexed implementation are separate proof obligations.

Run from this directory in a repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
