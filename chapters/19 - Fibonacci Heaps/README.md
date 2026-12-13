# Chapter 19 — Fibonacci Heaps

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §§19.1–19.2 Mergeable heaps | Cached minimum, constant-step root catenation, insertion, meld, linking, consolidation, and extract-min. Proofs cover ordering, key preservation, distinct root degrees after consolidation, and amortized bounds in the degree-slot cost model. The indexed-array variant verifies successful extraction at a supplied capacity. |
| §19.3 Key updates | Executable cascading cuts, decrease-key, standard deletion for integer keys, direct deletion and change-key. Proofs include decrease-key ordering and exact key replacement, direct deletion conservation, and aggregate and potential bounds for the modeled cut sequence. |
| §19.4 Degree | Fibonacci and golden-ratio size bounds, generalized child-loss thresholds, and a linear-height counterexample. |
| 19-1 Pisano deletion | Exact parent-pointer reset work, amortized bounds, and a family attaining logarithmic charge for non-minimum targets. |
| 19-2 Binomial heaps | Rank, size, depth and level-count identities, binary-carry meld and insertion, and additional priority-queue operations. |
| 19-3 Change-key and prune | The three change-key cases and their symbolic charges. Prune removes the requested number up to heap size, preserves the cached minimum while nodes remain, and has an amortized bound in the linked-primitive model. |
| 19-4 2–3–4 heaps | All six operations, subtree minimum caches, leaf handles, correctness proofs, and logarithmic path/work bounds. |

The functional reference uses persistent trees. Its path rebuilding, root scans, and sparse list bucket operations have their own implementation costs. The chapter's pointer and slot cost theorems use the documented abstract primitives. The degree bound assumes the child-rank invariant on a tree. A complete preservation theorem connecting every executable heap update to that invariant remains open. The indexed-array routine reports failure if the supplied degree capacity is exceeded. Automatic sizing is a separate proof obligation.

Run from this directory in a repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
