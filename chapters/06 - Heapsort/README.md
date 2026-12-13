# Chapter 6 · Heapsort

Lean 4 formalization of Chapter 6 of *Introduction to Algorithms*, third edition. The entry point is [Heap.lean](Heap.lean). Binary heaps use one-based indices and carry a separate active prefix length. The d-ary model uses zero-based indices for the parent and child formulas. Bounds count operations on an indexed array, with constant-time reads, writes and key comparisons in that model.

## Build and audit

From this directory, with Elan installed, run the following.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

Lean and Mathlib are pinned to 4.19.0. The dependency audit traverses the chapter declarations and accepts only the standard foundations `propext`, `Quot.sound` and `Classical.choice`.

## Heap representation

[Geometry](Heap/Geometry.lean) covers the index formulas and all seven exercises in §6.1. A nonempty heap of height $h$ has between $2^h$ and $2^{h+1}-1$ entries, and both endpoints are attained. The root of a subtree dominates every descendant. For distinct keys every minimum lies at a leaf, and every leaf can be the minimum for some assignment. An increasing array is a min-heap. In the exercise array, index 9 has value 7 and its parent has value 6. The leaves are exactly the indices from $\lfloor n/2\rfloor+1$ through $n$.

[Levels](Heap/Levels.lean) characterizes descendants at each depth and proves Exercise 6.3-3. There are at most $\lceil n/2^{h+1}\rceil$ nodes of height $h$. [Compatibility](Heap/Compatibility.lean) relates the child inequalities, parent inequalities and priority queue invariant.

## Heap maintenance and construction

| Exercise | Checked result |
| --- | --- |
| 6.2-1 | [BuildExamples](Heap/BuildExamples.lean) checks the worked max-heapify example. |
| 6.2-2 | Reversing the key order implements min-heapify with the same height bound. |
| 6.2-3, 6.2-4 | [Build](Heap/Build.lean) proves that a root already above both children stays fixed, as does a leaf. |
| 6.2-5 | The iterative loop agrees with the recursive repair. |
| 6.2-6 | A low key at the root and high keys below force a logarithmic descent. |
| 6.3-1, 6.3-2 | The worked build trace and an example where processing in ascending index order fails. |
| 6.3-3 | [Levels](Heap/Levels.lean) proves the bound for each subtree height. |

[BuildCosts](Heap/BuildCosts.lean) bounds the number of visits in bottom-up construction between ⌊n/2⌋ and ⌊n/2⌋ + n. The upper bound sums the subtree height budget over all nodes. The correctness proof maintains ordered subheaps below the current index as the index decreases. [BuildShape](Heap/BuildShape.lean) connects subtree cardinalities to the active array and proves that a child subtree occupies at most two thirds of its parent subtree.

## Heapsort

[Sort](Heap/Sort.lean) gives the worked trace for 6.4-1 and proves the invariant for 6.4-2. At every step the active prefix is a max-heap, the suffix is sorted, and every prefix entry is at most every suffix entry. A permutation of indices preserves every occurrence of a key. [SortCost](Heap/SortCost.lean) bounds the extraction work by (n−1)(1+⌊lg n⌋). [SortLower](Heap/SortLower.lean) gives the binary comparison-tree lower bound in 6.4-4.
[SortBest](Heap/SortBest.lean) proves that the extraction phase alone takes at least n⌊lg n⌋/32 charged steps for every input with distinct keys and n ≥ 512. This covers the best-case lower bound in 6.4-5, the two strictly sorted orders in 6.4-3, and an algorithm-specific worst-case lower bound. [SortTime](Heap/SortTime.lean) combines extraction and construction and expresses the tight bound in Mathlib asymptotic notation. If every key is equal, the extraction phase uses exactly n−1 exchanges for n ≥ 1 and zero sift swaps.

## Priority queues

| Exercises | Lean results |
| --- | --- |
| 6.5-1, 6.5-2 | [QueueDelete](Heap/QueueDelete.lean) and [Queue](Heap/Queue.lean) check the given extraction and insertion examples. |
| 6.5-3 | Minimum, extract-min, decrease-key and insert-min are the order duals of the max-heap procedures. |
| 6.5-4 | A bottom sentinel establishes a valid starting heap and ensures the guarded increase is legal. The direct insertion is equivalent. |
| 6.5-5, 6.5-6 | The upward repair preserves all edges except the one into the hole, with the additional inequalities needed for moving the parent down. Moving a parent requires one array write per iteration and a final write of the new key. |
| 6.5-7 | [Merge](Heap/Merge.lean) verifies FIFO and LIFO retrieval with strictly increasing timestamps. |
| 6.5-8 | Deletion replaces the removed key with the last key and chooses the repair direction from the parent comparison. The proof checks heap order, permutation of survivors, and the logarithmic visit bound. |
| 6.5-9 | The k-way merge keeps a min-heap of stream heads. [MergeProof](Heap/MergeProof.lean) proves that the result is sorted and is a permutation of the concatenated inputs, including empty streams and repeated keys. |

[MergeCost](Heap/MergeCost.lean) bounds charged work by $2k+n(5+3⌊\lg k⌋)$ for $k\ge1$. With nonempty streams $k\le n$, this gives $O(n\lg k)$ for $k\ge2$. The formula accounts for checking empty input streams. With one stream the work is linear.
floor)) for (kge1). With nonempty streams (kle n), this gives the requested (O(nlg k)) for (kge2). The formula also accounts for checking empty input streams. With one stream the work is linear.

## End-of-chapter problems

**6-1.** [DaryBuild](Heap/DaryBuild.lean) verifies the insertion build, gives a counterexample to equality with the bottom-up build, and proves an attained worst-case bound of order n lg n for binary heaps.

**6-2.** [Dary](Heap/Dary.lean) and [DaryDown](Heap/DaryDown.lean) give exact array index and depth formulas, prove increase-key, insertion and extraction, and bound the operations in terms of n and d. [DaryPerm](Heap/DaryPerm.lean) accounts for the multiplicities of keys. Each downward level scans at most d children, while each upward level checks one parent.

**6-3.** [Tableau](Heap/Tableau.lean) verifies the example, the corner tests for emptiness and fullness, and staircase lookup. [TableauRepair](Heap/TableauRepair.lean) proves that extract-min removes the smallest entry and repairs the grid in at most m+n visits. [TableauInsert](Heap/TableauInsert.lean) proves insertion by reversing coordinates and order, and proves exact accounting of entries for both operations. [TableauSort](Heap/TableauSort.lean) proves that repeated insertion and extraction sort n² keys in at most 4n³ visits. [TableauCost](Heap/TableauCost.lean) proves the exact worst-case recurrence for extraction, with T(2) = 1 and T(p+1) = T(p) + 1 for p = m+n ≥ 2. The grid model uses a top element as the empty-cell sentinel.
