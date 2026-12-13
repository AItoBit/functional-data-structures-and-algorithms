# Chapter 26 · Maximum Flow

The development uses finite capacity and flow matrices. The core cut identities
and augmentation lemmas are generic over linearly ordered additive commutative
groups. Executable flow solvers specialize to integer capacities.

| Source | Lean modules and results |
| --- | --- |
| §26.1 | Feasibility, conservation, weak duality, saturated cuts, antiparallel-arc splitting, multiple-terminal and vertex-capacity reductions, pruning, and LP constraints. |
| §26.2 | Residual paths, augmentation and residual cut certificates. Ford–Fulkerson and Edmonds–Karp return maximum flows and minimum cuts. The Edmonds–Karp analysis bounds augmentations and verifies the Figure 26.1 trace. |
| §26.3 | Exact integral flow–matching correspondence and the minimum DAG path-cover solver. |
| §26.4 | Preflows, admissible arcs, pushes, relabels, height invariants and a terminating generic maximum-flow solver. |
| §26.5 | Discharge and relabel-to-front, including a version that retains current-neighbor cursors. Successful runs return maximum flows. |
| Problems | Capacity updates and scaling, the consulting reduction, the split-grid escape construction, and correctness of a Hopcroft–Karp batch. |

The executable searches use finite dense representations. Ford–Fulkerson and
scaling enumerate bounded simple paths. The verified Edmonds–Karp augmentation
count is separate from the cost of the dense reference. Relabel-to-front uses
fuel. The grid path-extraction theorem, a global Hopcroft–Karp proof, and some
exercise and runtime results remain outside the checked coverage.

Keep Chapter 22 at its sibling path in the repository. Run the following from
this folder with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Examples.lean
```
