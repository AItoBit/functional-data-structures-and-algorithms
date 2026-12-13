# Chapter 8 · Sorting in Linear Time

Lean 4 formalization of Chapter 8 of *Introduction to Algorithms*, third edition, pp. 191–212. The entry point [Linear.lean](Linear.lean) imports the project under `CLRS.Linear`.

## Build and audit

Run these commands from this directory in a checkout of the repository. The project reuses the verified merging and merge-sort procedures from the sibling Chapter 2 project. Lean and Mathlib are pinned to 4.19.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

[Audit.lean](Audit.lean) traverses the proof dependencies of all chapter declarations, including private helpers. It allows only the standard foundations `propext`, `Quot.sound` and `Classical.choice`.

## 8.1 · Comparison sorting

[Lower](Linear/Lower.lean) models adaptive comparisons by binary decision trees. Any tree that correctly sorts all permutations of n distinct keys needs at least n! reachable results. If the comparison budget is h, there are at most 2^h results, yielding the worst-case lower bound.

| Exercise | Checked result |
| --- | --- |
| 8.1-1 | [LowerAdjacent](Linear/LowerAdjacent.lean) proves that each adjacent pair in sorted rank order must be compared on the path through a correct tree. [LowerExercises](Linear/LowerExercises.lean) gives a sorter with a path of depth n−1. |
| 8.1-2 | The factorial logarithm is a sum of logarithms. Upper and lower bounds on that sum give Θ(n log n). |
| 8.1-3 | At most 2^(Cn) inputs can finish in Cn comparisons. For sufficiently large n this excludes each requested fraction, including 1/2^n. |
| 8.1-4 | [LowerBlocks](Linear/LowerBlocks.lean) counts the independently permuted ordered blocks, giving (k!)^(n/k) possibilities and the associated lower bound. |

## 8.2 · Counting sort

[Count](Linear/Count.lean) gathers records in key order and preserves every tied subsequence. [CountTrace](Linear/CountTrace.lean) models the decreasing traversal of cumulative-count placement. [CountPrefix](Linear/CountPrefix.lean) builds the histogram and prefix counts.

| Exercise | Checked result |
| --- | --- |
| 8.2-1 | [CountExamples](Linear/CountExamples.lean) checks the histogram, prefix positions and sorted records. |
| 8.2-2 | Each tied subsequence appears in exactly its original order. |
| 8.2-3 | [CountOutput](Linear/CountOutput.lean) verifies that forward traversal still places records in their key blocks. It reverses ties. |
| 8.2-4 | [CountWork](Linear/CountWork.lean) counts the preprocessing and query work. A range query is the difference of two prefix counts. The model charges linear preprocessing and constant indexed query work. |

## 8.3 · Radix sort

[Radix](Linear/Radix.lean) proves that stable passes from the least significant digit preserve the order already established within each group. [RadixCounting](Linear/RadixCounting.lean) instantiates the passes with counting sort, obtaining a sorted stable permutation with work proportional to the number of passes times the sum of input size and radix. [RadixBits](Linear/RadixBits.lean) proves a constant-factor bound for the standard bit-group size.

| Exercise | Checked result |
| --- | --- |
| 8.3-1 | [RadixExercises](Linear/RadixExercises.lean) checks all three passes on the chapter's word example. |
| 8.3-2 | Insertion and merge sort preserve ties under the given comparisons. The checked heap and Lomuto examples can reorder ties. Original-index decoration makes a key order stable. |
| 8.3-3 | The digit induction applies the previous-pass sortedness to ties in the next digit. |
| 8.3-4 | Three stable base-n passes sort integers in [0,n³) in linear work. |
| 8.3-5 | The worst decimal MSD pass count for d digits is (10^d−1)/9. A breadth-first traversal can form 10^d piles, while a depth-first traversal needs at most 9d+1 active or pending piles. |

## 8.4 · Bucket sort

[Bucket](Linear/Bucket.lean) distributes records by indexed bucket, sorts the buckets and concatenates them. Whenever ordering the bucket indices implies the corresponding key order, the result is a sorted permutation. [BucketLaw](Linear/BucketLaw.lean) derives the exact occupancy second moment and the expected budget 3n−1 for n independent uniform placements into n buckets under its work convention. [BucketArray](Linear/BucketArray.lean) proves equivalence for a materialized vector implementation of both the insertion-sort and merge-sort variants.

| Exercise | Checked result |
| --- | --- |
| 8.4-1 | The chapter's ten entries are distributed, sorted inside buckets and concatenated. |
| 8.4-2 | A reverse-ordered single bucket forces quadratic insertion work. A merge-based fallback bounds the worst case while preserving the upper bound for the expected work. |
| 8.4-3 | Two independent fair flips give E[X²] = 3/2 and E[X]² = 1. |
| 8.4-4 | [BucketCircle](Linear/BucketCircle.lean) derives uniform buckets from squared radius under normalized disk area. |
| 8.4-5 | [BucketContinuous](Linear/BucketContinuous.lean) proves that applying a continuous CDF yields the uniform law, including when the CDF has flat regions. [BucketMeasure](Linear/BucketMeasure.lean) connects independent sampling and these bucket laws to the work bound. |

The expected bounds use independent draws. Identical marginal laws alone do not control the probability that two samples land in the same bucket.

## End-of-chapter problems

| Problem | Checked result |
| --- | --- |
| 8-1 | [LowerLeaves](Linear/LowerLeaves.lean) counts reached leaves and their probabilities. [LowerMean](Linear/LowerMean.lean) proves the external path length recurrence, the minimum recurrence and the average lower bound. [LowerRandom](Linear/LowerRandom.lean) selects deterministic branches with no larger mean comparison cost and derives the randomized lower bound. |
| 8-2 | [CountBinary](Linear/CountBinary.lean) verifies binary two-pointer partition, and [CountStable](Linear/CountStable.lean) verifies stable in-place shifting. Stable linear counting passes give linear work per radix digit. [CountCyclePlan](Linear/CountCyclePlan.lean) verifies the in-place cycle placement for the general finite key range. |
| 8-3 | [RadixIntegers](Linear/RadixIntegers.lean) orders canonical nonnegative integer digit strings by length then value. [RadixSigned](Linear/RadixSigned.lean) handles signed integers by reversing the magnitude order for negatives. [RadixStrings](Linear/RadixStrings.lean) verifies the MSD algorithm for finite-alphabet strings. The word count is charged alongside character count, so empty strings are included. |
| 8-4 | [Jugs](Linear/Jugs.lean) verifies exhaustive cross-color matching in exactly n² tests. [JugsQuick](Linear/JugsQuick.lean) verifies pivot matching and recursion using only cross-color comparisons. [JugsLower](Linear/JugsLower.lean) proves the ternary-tree lower bound. [JugsCost](Linear/JugsCost.lean) and [JugsMean](Linear/JugsMean.lean) prove the attained quadratic worst case and the exact expected comparison count under fresh uniform choices. |
| 8-5 | [Average](Linear/Average.lean) proves the moving-average equivalence and checks the 2-sorted example. [AverageLanes](Linear/AverageLanes.lean) proves the residue-class decomposition. [AverageMerge](Linear/AverageMerge.lean) uses verified merge sort on each class and balanced merging of the classes. [AverageLower](Linear/AverageLower.lean) bounds lane sorting, and [AverageDecision](Linear/AverageDecision.lean) proves the fixed-k comparison lower bound by encoding a rank's lane at every leaf. |
| 8-6 | [LowerMerge](Linear/LowerMerge.lean) derives the binomial interleaving count and the decision-tree information bound. Then it proves that adjacent ranks in different lists must be compared. Alternating the source lists gives the exact 2n−1 worst-case lower bound. |
| 8-7 | [ColumnFirst](Linear/ColumnFirst.lean) verifies the first misplaced value argument. [Column](Linear/Column.lean) proves the 0–1 principle by commuting comparators with thresholds. [ColumnStages](Linear/ColumnStages.lean) expresses the columnsort operations. [ColumnWidth](Linear/ColumnWidth.lean) bounds the dirty band, [ColumnBand](Linear/ColumnBand.lean) verifies the final half-column shift, and [ColumnPermutation](Linear/ColumnPermutation.lean) verifies that the output preserves all records. |

The operation bounds use the chapter's indexed-access and key-comparison models. For 8-5, the finite lane comparison bound is n times the ceiling of the base-two logarithm of the maximum lane length. The merge bound is n times the ceiling of the base-two logarithm of k. This records the small and degenerate cases separately from logarithmic asymptotics. The chapter notes about other implementations and machine models are historical context. Original-index decoration requires O(n) extra index words and one tie-break comparison per primary-key tie.

For 8-7(g,h), the reshape is the packed transpose. View the original columns as a single column-major sequence. Write that sequence row by row into the reshaped grid, and undo the reshape with the inverse permutation. This definition applies even when s does not divide r. Every contiguous zero prefix of an original column contributes counts to the residues modulo s that differ by at most one. Across the s original columns the imbalance is at most s. Thus the proof gives at most s dirty rows even without divisibility, and the same even r≥2s² bound suffices for this reshape. [ColumnPacking](Linear/ColumnPacking.lean) gives the forward and inverse index maps. [ColumnExample](Linear/ColumnExample.lean) checks the worked figure separately, including its success below the uniform row bound.
