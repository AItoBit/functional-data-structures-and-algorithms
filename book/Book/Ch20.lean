import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Finding the next key in a vEB tree" =>
%%%
tag := "ch20"
%%%

[van Emde Boas Trees](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/20%20-%20van%20Emde%20Boas%20Trees)

In a set of four-bit integers, how can we jump directly from 7 to 13 without probing every number in between?

Split a key into its high and low bits. With four bits, each high part identifies a cluster of four consecutive numbers, and the low part gives a position inside it. A van Emde Boas tree caches the minimum and maximum of a nonempty set. It stores the minimum separately and organizes the remaining keys into clusters. A summary tree stores precisely the indices of nonempty clusters.

A strict successor must exceed the query. A query below the minimum is easy. Otherwise, compare its low part with the maximum of its cluster, if present. If a larger local key exists, search that cluster. If none exists, ask the summary for the next occupied cluster and read its minimum.

# Across an empty cluster

Store 2, 4, 7, 13 and 14. Set aside the minimum 2. Cluster 1 holds low parts 0 and 3. Cluster 3 holds 1 and 2. The summary contains 1 and 3. For query 5 the low part is 1, so the larger low part 3 in cluster 1 gives the answer 7.

For query 7 the local maximum equals the query’s low part. The summary’s strict successor of 1 is 3, skipping empty cluster 2. The minimum low part at cluster 3 is 1. Recombining the two pieces gives 13. The following calculation checks the split and reconstruction.

```lean
example : 7 / 4 = 1 ∧ 7 % 4 = 3 ∧ 3 * 4 + 1 = 13 := by
  decide
```

# Exclude every smaller candidate

[`successor_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/20%20-%20van%20Emde%20Boas%20Trees/VEB/TreeSuccessor.lean#L134)

```
theorem successor_correct (w : ℕ) (t : Tree) (x : ℕ) (v : Valid w t) :
    Success w t x (successor w t x)
```

Under recursive validity, `Success` requires a returned key to belong to the set, exceed the query and be no larger than any other qualifying key. Returning `none` requires every key to be at most the query. The proof recurses on a smaller bit width.

In the branch using the summary, any qualifying key must lie in a later cluster. The summary chooses the least such index. Within that cluster the cached minimum wins. Beyond it, even the lowest possible position gives a larger number. These two comparisons establish minimality across the entire universe.

The sparse implementation searches an association list for a cluster. A bound on recursive descents does not include the full cost of those dictionary lookups.

# Practice

What are the successors of 1, 12 and 14 in the same tree?

*Solution.* The first query returns the cached minimum 2. The second finds 13 locally in cluster 3. The third exhausts that cluster and the summary, giving `none`.
