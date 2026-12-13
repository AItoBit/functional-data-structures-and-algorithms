# Chapter 17 — Amortized Analysis

This Lean 4 project accompanies Chapter 17 of *Introduction to Algorithms*, third edition.

| Material | Modules and results |
| --- | --- |
| §17.1 Aggregate analysis | `Stack` proves exact stack work and the aggregate bound. `Counters` verifies binary increment and its aggregate flip bound. |
| §17.2 Accounting method | `Stack` and `Counters` prove the credit inequalities. The models include batched stack operations, backups, a two-stack queue, and increment/reset. |
| §17.3 Potential method | `Potential` proves telescoping and total work bounds. `Powers` and `HeapHalf` verify power-of-two costs, heap operations, and retaining the lower half. |
| §17.4 Dynamic tables | `DynamicTables` verifies doubling, contraction, occupancy, and the bound of three charged operations per update from an empty table. `TableExercises` treats alternative resizing policies. |
| Problem 17-1 | `BitReverseNaive` verifies digit reversal and its involutive permutation. `BitReverse` computes reversed indices by incrementing a reversed counter, verifies each index, and bounds the modeled work. The permutation uses an output buffer. |
| Problem 17-2 | `BinaryBins` verifies search and insertion in sorted arrays of power-of-two sizes, plus deletion by rebuilding. |
| Problem 17-3 | `WeightBalanced` and `WeightRepair` verify balanced rebuilding, logarithmic height, and an amortized repair bound for single-path structural edits. |
| Problem 17-4 | `Restructuring` verifies the potential drop in propagation cases and proves linear aggregate restructuring for traces of local updates. |
| Problem 17-5 | `MoveToFront` proves the online adversarial lower bound and a factor-four competitive bound in the chapter's access-and-transposition cost model. |

Costs count the operations specified by each model. The red-black trace bound is conditional on the trace rules. The module checks selected implementation cases and leaves a complete refinement from the Chapter 13 implementation to those traces open.

Run these commands from this chapter's directory in the repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

The audit traverses the proof dependencies of all chapter modules and accepts only Lean's standard foundations.
