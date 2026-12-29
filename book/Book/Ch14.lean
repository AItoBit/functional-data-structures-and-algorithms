import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Selecting a key by its position" =>
%%%
tag := "ch14"
%%%

[Augmenting Data Structures](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/14%20-%20Augmenting%20Data%20Structures)

A sorted list makes the fourth smallest key easy to describe. How can a tree find it without constructing that list?

Attach a natural number to each node. The number counts the keys in its whole subtree, including the node itself. Empty trees have size zero. When rebuilding a node, add its two child summaries and one. The invariant `Sound` requires that equation to hold throughout the tree.

Imagine the inorder list split into three consecutive pieces. First come all the left keys, then the root key, then all the right keys. The cached left size is exactly the zero-based position of the root. A single comparison tells us which piece contains the requested position. Only a move to the right changes the requested index.

# The fourth key takes a right turn

Put 7 at the root, with keys 2 and 5 in the left subtree. The right subtree has root 13 and children 11 and 17. The fourth smallest key has index 3. At 7 the left size is 2, so the query skips two keys and the root. The remaining index is zero.

At 13 the left size is 1. Go left without changing the index. At 11 the left size is zero and the requested position matches it. The search returns 11 after three node visits. We can check the change of coordinates by comparing two ordinary list lookups.

```lean
example : [2, 5, 7, 11, 13, 17][3]? =
    [11, 13, 17][3 - (2 + 1)]? := by decide
```

# Turn a cache into a list equation

[`select_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/14%20-%20Augmenting%20Data%20Structures/Augment/OrderStatistics.lean#L52)

```
theorem select_correct (t : OTree α) (h : Sound t) (i : ℕ) :
    (select t i).1 = (contents t)[i]?
```

The result of `select` pairs an optional key with a visit count. The theorem identifies its first component with safe indexing into the inorder list. The key step is `size_length`, which turns the cached size of the left child into the actual length of its list. This replacement is justified by the soundness hypothesis.

Induction on the tree now has three cases at a node. Equality selects the head after the left list. A smaller index stays in that list. A larger index crosses the list boundary and skips the head as well. The induction hypothesis has to accept any index because the right branch changes it. Empty trees return `none`, covering out-of-range queries too.

Cache consistency suffices for inorder lookup. To interpret the answer as an order statistic we need sorted contents. A logarithmic visit bound additionally needs a height bound.

# Practice

Suppose the left subtree under 7 incorrectly reports size 3. What happens to the original query?

*Solution.* The root sees equality and returns 7 immediately. Its visit count improves while its answer becomes wrong, which explains the separate correctness and cost theorems.
