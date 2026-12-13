# Chapter 7 · Quicksort

Lean 4 formalization of Chapter 7 of *Introduction to Algorithms*, third edition, pp. 170–190. [Quick.lean](Quick.lean) imports the project under `CLRS.Quick`.

## Build and audit

Run these commands from this directory with Elan installed. The toolchain and Mathlib are pinned to 4.19.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

[Audit.lean](Audit.lean) checks transitive dependencies of all logical declarations in the chapter modules, including private helpers. It allows only Lean's standard foundations `propext`, `Quot.sound` and `Classical.choice`.

## 7.1 · Description of quicksort

[Core](Quick/Core.lean) implements Lomuto partition on inclusive one-based subarrays. The invariant identifies the processed entries at most the pivot, the processed entries above it, and the remaining unscanned interval. The result places the pivot at its final index, partitions the two sides, and preserves all keys and all positions outside the subarray. [CoreSort](Quick/CoreSort.lean) proves that recursively sorting those sides gives an ordered permutation for every pivot selection strategy.

| Exercise | Checked result |
| --- | --- |
| 7.1-1 | [CoreCases](Quick/CoreCases.lean) checks the worked partition, including the returned index and complete array. |
| 7.1-2 | Lomuto returns the last index on equal keys. A modified partition returns the middle index when all keys are equal. |
| 7.1-3 | The scan makes exactly r−p comparisons on the interval [p,r], with a constant amount of charged work per visit. |
| 7.1-4 | Applying the same procedure to the dual order gives a descending permutation. |

## 7.2 · Performance

[Rates](Quick/Rates.lean) models the comparisons by a binary partition tree. [RatesCore](Quick/RatesCore.lean) constructs such a tree for the actual implementation and identifies its size and cost. A chain attains the exact worst bound n(n−1)/2. [RatesBest](Quick/RatesBest.lean) constructs an integer balanced tree attaining order n log n. The entropy estimate gives a logarithmic factor in the best-case lower bound. [RatesBalance](Quick/RatesBalance.lean) proves the matching order for fixed proportional splits, including the nine-to-one split.

| Exercise | Checked result |
| --- | --- |
| 7.2-1 | [RatesRecurrence](Quick/RatesRecurrence.lean) verifies quadratic lower and upper bounds by substitution for successive decrements with positive linear work. |
| 7.2-2 | [CoreCost](Quick/CoreCost.lean) proves n−1 calls and n(n−1)/2 comparisons for equal keys regardless of pivots. |
| 7.2-3 | The same count holds on strictly decreasing input with Lomuto's last pivot. |
| 7.2-4 | [RatesNear](Quick/RatesNear.lean) proves a family with one inversion, linear insertion work and quadratic last-pivot comparisons. |
| 7.2-5 | [RatesDepth](Quick/RatesDepth.lean) gives exact minimum and maximum stopping depths in the ideal proportional model, with positive denominators −ln α and −ln(1−α). |
| 7.2-6 | [RatesPivot](Quick/RatesPivot.lean) counts good ranks and proves that the probability differs from 1−2α by at most 2/n. [RatesDistribution](Quick/RatesDistribution.lean) connects this probability to a uniform random input order. |

## 7.3 · Randomized quicksort

[CoreSort](Quick/CoreSort.lean) swaps the selected offset into the last position and calls Lomuto. For each fixed input, the expected cost averages the pivot choices. [CoreCost](Quick/CoreCost.lean) bounds the number of draws between ⌊n/2⌋ and n−1 on every run for n≥1 and gives exact counts on extremal inputs. These bounds cover 7.3-2. [CoreRandom](Quick/CoreRandom.lean) proves that a legal minimum-pivot strategy attains the exact quadratic worst case on every fixed distinct-key input. Exercise 7.3-1 instead concerns the expectation over fresh random choices.

## 7.4 · Analysis

[Expect](Quick/Expect.lean) proves that distinct ranks i<j are compared precisely when one of the endpoints is the earliest pivot among ranks i through j. The probability is 2/(j−i+1). [ExpectTrace](Quick/ExpectTrace.lean) proves the statement for an actual recursive comparison trace and accounts for each pair at most once. [ExpectRates](Quick/ExpectRates.lean) derives the exact mean 2(n+1)H_n−4n and its tight asymptotic bound.

| Exercise | Checked result |
| --- | --- |
| 7.4-1 | The extremal branch proves a quadratic lower bound for the maximum recurrence. |
| 7.4-2 | Every binary partition tree has a logarithmic average depth bound, yielding the best-case lower bound. |
| 7.4-3 | The sum of squares is bounded by the endpoint value, attained by an empty child. |
| 7.4-4 | The distinct-key expected comparison count is Θ(n log n). |
| 7.4-5 | [Hybrid](Quick/Hybrid.lean) leaves small blocks unsorted, proves that blocks are mutually ordered, and bounds a single final insertion sort by n+kn comparisons. [HybridCost](Quick/HybridCost.lean) solves the uniform rank recurrence to obtain the total upper bound of order nk+n ln(n/k). |
| 7.4-6 | [MedianLimit](Quick/MedianLimit.lean) gives the limiting balanced-split probability 1−6a²+4a³ for a=min(α,1−α). |

[CoreMean](Quick/CoreMean.lean) averages the actual array partition recursion over fresh uniform offsets and transports those offsets to uniform ranks for distinct keys. It agrees with the pair-indicator mean and, for the cutoff variant, with the recurrence in HybridCost. A pivot tape encodes an offset already uniform in the appropriate range. The modulo operation in the executable procedure keeps arbitrary tapes in bounds.

For 7.4-5, the analysis of the partition phase uses distinct keys. The finishing comparison bound holds even with duplicates. The theoretical cost expression favors a constant cutoff. Its proxy with unit coefficients is minimized at 1, and sizes 0 and 1 already terminate in the program. [HybridTotal](Quick/HybridTotal.lean) combines the indexed partition expectation with the uniform finishing budget. A practical cutoff depends on the costs of comparison and movement and can be timed on representative inputs.

## End-of-chapter problems

| Problem | Checked result |
| --- | --- |
| 7-1 | [Hoare](Quick/Hoare.lean) proves that both scans have sentinels, the split stays inside the interval and the keys on the left are at most the keys on the right. [HoareReads](Quick/HoareReads.lean) checks every index read by the scans. [HoareSort](Quick/HoareSort.lean) gives the worked trace and full recursive sorting theorem. |
| 7-2 | [Equal](Quick/Equal.lean) and [CoreRandom](Quick/CoreRandom.lean) give the exact equal-key quadratic count for two-way partition. The executable three-way list partition yields strict lower and upper regions and an equal region that is skipped. [EqualExpected](Quick/EqualExpected.lean) bounds its mean by the distinct-key comparison budget under fresh uniform choices, including arbitrary duplicate multiplicities. |
| 7-3 | [ExpectRecurrence](Quick/ExpectRecurrence.lean) verifies the indicator weights, exact symmetric recurrence, logarithmic sum estimate and substitution upper bound. [ExpectFresh](Quick/ExpectFresh.lean) supplies the recursive fresh-pivot experiment. |
| 7-4 | [Stack](Quick/Stack.lean) verifies the tail-recursive and smaller-first versions. [StackBounds](Quick/StackBounds.lean) and [StackWitness](Quick/StackWitness.lean) prove the ascending linear-depth witness and tight logarithmic smaller-first depth. [StackRandomCost](Quick/StackRandomCost.lean) proves that the randomized schedule preserves comparisons for each fixed interval tape. |
| 7-5 | [Median](Quick/Median.lean) counts the triples by pivot rank. [MedianLimit](Quick/MedianLimit.lean) proves limiting gains of 3/2 at the middle rank and 13/9 for a middle-third pivot. [MedianPivot](Quick/MedianPivot.lean) proves a comparison lower bound for each execution that selects pivots by median of three. |
| 7-6 | [Fuzzy](Quick/Fuzzy.lean) verifies a recursive randomized partition algorithm. It returns a permutation and nondecreasing witnesses inside the respective intervals. [FuzzyCost](Quick/FuzzyCost.lean) proves exact linear work when all intervals share a point. [FuzzySeparated](Quick/FuzzySeparated.lean) proves a sharp worst expected bound of order n log n, attained by separated singleton intervals. |

The operation bounds charge key comparisons, pivot draws, and a fixed number of indexed operations per partition visit. The stack bound refers to algorithm frames. The functional implementations make these cost conventions explicit. For the fuzzy-sort bound, one visit charges the constant work for each entry in the local scans. The cited chapter notes about other implementations and adversarial input generation are historical context.
