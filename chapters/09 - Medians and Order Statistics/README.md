# 09 · Medians and Order Statistics

Lean 4 formalization of Chapter 9 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein. The project reuses verified sorting, heap, and partition code from Chapters 2, 6, and 7.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

Open this directory from the repository checkout so Lake can resolve the sibling chapters. The toolchain and Mathlib versions are pinned. The audit traverses the dependencies of the logical declarations in every chapter module and checks them against the standard Lean foundations.

| Chapter material | Formalization |
| --- | --- |
| §9.1 Minimum and maximum | `Extrema` proves exact comparison counts for separate scans and the paired algorithm. `ExtremaDecision` and `AdversaryRun` prove the decision-tree lower bounds on distinct inputs. |
| 9.1-1 to 9.1-2 | `Tournament.second_spec` bounds second-smallest selection by n + ⌈lg n⌉ − 2 comparisons. `Extrema.simultaneous_lower` proves the lower bound ⌈3n/2⌉ − 2. |
| §9.2 Randomized selection | `RandomSelect` and `RandomRank` verify selection and the expected linear comparison bound for fresh uniform pivots. `RandomWorst` gives a family attaining n(n−1)/2 comparisons. |
| 9.2-1 to 9.2-4 | `RandomSelect`, `RandomMean`, and `RandomLoop` verify nonempty recursive ranges, independence of the pivot indicator and counterfactual recursive cost, the iterative algorithm, and a worst-case pivot sequence for the chapter example. |
| §9.3 Worst-case linear selection and 9.3-2 | `DetSelect`, `DetPivot`, and `DetCost` verify deterministic selection with groups of five or seven. The selector returns a valid order statistic with ties and uses at most 200n charged operations. |
| 9.3-1 | `DetPivot` proves the groups-of-three split bound and the lack of linear slack in the usual recurrence argument. That recurrence gives an upper bound and does not establish a superlinear lower bound for the unmodified algorithm. |
| 9.3-3 to 9.3-5 | `ExercisesSort` bounds median-pivot sorting. `DetCertificate` and `DetRecover` recover both sides of the selected key from the comparison trace. `DetMedianOracle` reduces arbitrary selection to a median oracle. |
| 9.3-6 to 9.3-9 | The `Exercises` modules verify quantiles, closest-to-median selection, the lower median of two sorted arrays, and the optimal horizontal pipeline. |
| 9-1 Largest i numbers | `Largest` and `LargestHeap` verify sorting, heap extraction, and selection followed by sorting. They give a two-sided sorting bound and work bounds for heap extraction and selection followed by sorting in their stated cost models. |
| 9-2 Weighted median | The `Weighted` modules verify sorting-based and linear-work algorithms, the equal-weight reduction, and the one- and two-dimensional Manhattan distance minimizers. |
| 9-3 Small order statistics | The `Small` modules verify recursively paired selection, the work recurrence with an abstract selection charge, and the fixed-rank and proportional-rank bounds. |
| 9-4 Alternative analysis | The `Alt` modules prove the probability for a pair of ranks to be compared, connect the indicator sum to the recursive comparison count, and bound its expectation by 4n. |

The groups-of-three issue is discussed in [Selection Algorithms with Small Groups](https://arxiv.org/abs/1409.3600). The exercise's claimed lower bound is outside the proved results.

Cost models are stated in the corresponding modules. Randomized selection counts partition comparisons under fresh uniform pivots. Deterministic and weighted selection use explicit linear pass charges, with exact real arithmetic for weights. Heap extraction counts heapify visits. These are mathematical operation bounds independent of Lean runtime. The core rank API uses zero-based indices. The small-order-statistic API uses one-based ranks, matching Problem 9-3.
