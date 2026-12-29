import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Why red-black paths stay short" =>
%%%
tag := "ch13"
%%%

[Red-Black Trees](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/13%20-%20Red-Black%20Trees)

Two failed searches in the same red-black tree can visit different numbers of keys. How far apart can their costs be?

Imagine writing down a letter for every internal node on a search path. In a valid red-black tree the first letter is B, two copies of R never appear consecutively, and every path to an empty subtree has the same number of Bs. These constraints permit quite different shapes on opposite sides of the root.

The Lean predicate `Balanced t n` records the common count of black internal nodes. An empty subtree contributes zero. Combining children requires identical counts, and a black parent adds one. A red parent leaves the count unchanged and requires both children to be black at their roots. By indexing the predicate with the count, Lean makes the agreement between children explicit at every construction step.

# Two searches under the same root

Start with black root 8 and a black left child 4 with no children. On the right, put a red node 12 with black children 10 and 14. Give 14 a red right child 15. All unmentioned children are empty. Check the color rule first, then trace a few paths. Each crosses exactly two black internal nodes.

Searching for 1 visits 8 and 4 before reaching an empty subtree. Searching for 16 visits 8, 12, 14 and 15. The longer path uses every available slot for a red node after a black one. The following check counts internal visits on these two paths and shows that the factor of two can be attained.

```lean
example : [8, 12, 14, 15].length = 2 * [8, 4].length := by
  decide
```

# Compare both paths to one count

[`any_path_within_twice`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/13%20-%20Red-Black%20Trees/RedBlack/Properties.lean#L57)

```
theorem any_path_within_twice {t : Tree α} {n : ℕ} (h : Balanced t n)
    {d e : ℕ} (hd : d ∈ leafDepths t) (he : e ∈ leafDepths t) : d ≤ 2 * e
```

The theorem accepts two members of `leafDepths t`, the list of depths of empty subtrees. One application of `depth_bounds` bounds the first depth by the height. Another puts the second depth at least at the black count, with an extra unit if this subtree starts red.

The height bound uses the same correction. For black roots the height is at most twice the black count. For red roots it may be one greater, but the lower bound on the second path has gained a whole unit too. These inequalities suffice to compare the two paths even in the middle of a larger tree.

The proof needs no ordering on keys. An incorrectly ordered tree can satisfy the same depth inequality and still give wrong search answers.

# Practice

Recolor node 12 black without changing anything else. Which requirement fails, even though there are still no adjacent red nodes?

*Solution.* The left path still has two black nodes. Every right path now has three. The two child counts at 8 can no longer be combined.
