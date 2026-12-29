import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Shrink the heap, grow the answer" =>
%%%
tag := "ch06"
%%%

[Heapsort](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/06%20-%20Heapsort)

After moving the largest key to the end of an array, how can we prove that no later repair will disturb it?

Think of the array as two adjacent regions. The active prefix is a binary max-heap, where each parent dominates its children. The suffix is already in nondecreasing order. A third condition connects the regions. Every active key is at most every key in the suffix. This comparison across the boundary rules out an ordered suffix that contains a key too small for its place.

The binary model uses positions starting at one. For an active prefix of length k, exchange the root and position k. Declare position k finished and shorten the active prefix by one. Only the new root can initially violate heap order in the shorter prefix. Sifting it down through larger children restores the heap while leaving the suffix alone.

# Two extractions from five keys

Start with the valid heap `[9, 7, 8, 2, 5]`. Exchanging 9 with 5 gives `[5, 7, 8, 2]` followed by the finished key 9. The larger child of 5 is 8, so the first repair produces `[8, 7, 5, 2]`. The displaced 5 has no active children.

Now exchange 8 with 2. The active prefix `[2, 7, 5]` becomes `[7, 2, 5]` after one sift. The suffix is `[8, 9]`. To check separation it suffices here to compare the largest active key with the first finished key. The inequalities below also check the two remaining heap edges and the order within the suffix.

```lean
example : 2 ≤ 7 ∧ 5 ≤ 7 ∧ 7 ≤ 8 ∧ 8 ≤ 9 := by decide
```

# Stop with at most one active key

[`heapsort_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/06%20-%20Heapsort/Heap/Sort.lean#L48)

```
theorem heapsort_correct (n : ℕ) (A : Arr α) :
    Permutes n A (heapsort n A) ∧
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → heapsort n A i ≤ heapsort n A j
```

The theorem promises a permutation of the input over the designated range and ordered values at every pair of positions in that range. The proof starts by building a heap over the whole input. With an empty suffix, its ordering and separation conditions hold vacuously. Building the heap also preserves the multiplicity of each key.

The step lemma applies a transition rule using the correctness and permutation properties of heap repair. Repeated applications leave either zero or one active key. Two ordered positions are then both in the suffix, identical in the prefix or separated by the boundary. The invariant covers every case and still carries the original permutation guarantee.

The theorem allows equal keys. Preserving every occurrence in a permutation leaves open whether records with equal keys retain their arrival order.

# Practice

Continue the trace for one more extraction. Which key moves into the suffix, and does the new root have to move down?

*Solution.* The 7 joins `[8, 9]`. The active prefix becomes `[5, 2]`. Its only child is smaller than 5, so the repair leaves it unchanged.
