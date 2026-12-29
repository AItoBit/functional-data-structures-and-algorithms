import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Give equal keys their own block" =>
%%%
tag := "ch07"
%%%

[Quicksort](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/07%20-%20Quicksort)

If every key equals the pivot, how much of the list still needs to be sorted after one partition?

Quicksort delegates work to smaller lists. A two-way partition can hand almost the entire input back to the next call when keys repeat. A three-way partition gathers keys strictly below the pivot, keys equal to it and keys strictly above it. The middle block is already ordered and can go straight into the result.

The chapter separates pivot selection from sorting. A function called a tape supplies a natural number at each choice point. Reducing that number modulo the current list length yields a valid index whenever the list is nonempty. Remove exactly that occurrence, split the rest and put the pivot at the front of the equal block. The two remaining calls are both strictly smaller.

# Three fours with one pivot

Take `[4, 1, 4, 7, 2, 4]` and a tape value of 8. Reducing 8 modulo 6 selects index 2, the second 4 in zero-based indexing. Removing it leaves `[4, 1, 7, 2, 4]`. The split returns `[1, 2]` below, `[4, 4]` equal and `[7]` above.

Return the pivot to the middle block and the three block lengths become 2, 3 and 1. Only three keys enter the two recursive calls combined. The check reconstructs the middle block from the remainder. If we repeat the experiment with six identical keys, both outer blocks are empty and the first partition settles every key.

```lean
example :
    4 :: [4, 1, 7, 2, 4].filter (fun x => x == 4) =
    [4, 4, 4] := by decide
```

# Prove order across the joins

[`quick_spec`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/07%20-%20Quicksort/Quick/Equal.lean#L113)

```
theorem quick_spec (tape : ℕ → ℕ) (j : ℕ) (xs : List α) :
    (quick tape j xs).Perm xs ∧ (quick tape j xs).Pairwise (· ≤ ·)
```

For every tape, starting index and list over a linearly ordered type, the theorem gives both permutation and pairwise order. The recursive permutation proofs extend through concatenation. Composing them with the partition and selection permutations restores the input, including the one occurrence set aside as pivot.

For order, the proof expands the pairwise condition on a concatenation. Each outer block is ordered by recursion. All middle elements equal the pivot. The outer permutations transfer membership back to the original partition, so its strict inequalities still apply to the recursively sorted keys. These comparisons settle every pair drawn from different blocks.

Correctness for every tape gives no probability distribution over choices. A tape that repeatedly selects the smallest distinct key can still lead to highly uneven recursion.

# Practice

On the same six keys, select 1 as pivot instead. How many keys enter each recursive call? How many copies of 4 will those calls receive altogether?

*Solution.* The lower block is empty. The upper block receives five keys, including all three copies of 4. Only the selected 1 stays out of recursion.
