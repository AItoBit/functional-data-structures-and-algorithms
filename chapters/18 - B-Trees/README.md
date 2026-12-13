# Chapter 18 — B-Trees

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §18.1 Structure and height | Occupancy, uniform leaf depth, the exact logarithmic height bound, sharp key-count bounds, the degree-one counterexample, Figure 18.1 and five-key shapes, and red-black contraction to 2–3–4 trees. |
| §18.2 Search and insertion | Executable search returning a page path and slot, minimum and predecessor, verified median splits and top-down insertion, uniform-degree occupancy and ordering preservation, and separate internal and leaf degrees. |
| §18.2 Work and examples | Page I/O accounting, binary in-page search and its degree-independent bound, page-degree optimization, and checked insertion configurations. |
| §18.3 Deletion | Executable top-down deletion, sibling rotations and merges, root contraction, key conservation, and checked Figure 18.8 and Exercise 18.3-1 configurations. |
| 18-1 Secondary-storage stacks | Page traffic and the one-page boundary example, plus refinement and amortized bounds for the two-page algorithm. |
| 18-2 Join and split | Executable spine join and descent split for 2–3–4 trees, exact ordered partition and height properties, join cost, and a telescoping lemma for abstract join chains. |

The algorithms use functional page representations. The I/O estimates count the abstract page actions described by their respective models. `ascending` and `nodeCount` compute the page count for Exercise 18.2-4. A global shape-preservation and search-completeness proof for deletion and the link from the executable split's work to the telescoping lemma are separate proof obligations.

Run from this directory in a repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
