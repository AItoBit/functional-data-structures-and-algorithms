import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Delete a node, keep the order" =>
%%%
tag := "ch12"
%%%

[Binary Search Trees](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/12%20-%20Binary%20Search%20Trees)

Two deletion policies choose different replacement roots. How can both operations leave the same ordered collection?

Read a binary tree by visiting its left subtree, then its root, then its right subtree. In the chapter's strict search tree, this inorder list must be strictly increasing. The condition tells us where to look for a key and rules out duplicates. It also gives a simple way to compare the contents of trees with different shapes.

Deleting the root joins its former subtrees. If either is empty, use the other one. With two nonempty subtrees, we can promote the smallest key on the right or the largest key on the left. The promoted key has to leave its old location. Otherwise the operation would duplicate it in the traversal.

# Two ways to remove six

Take a root 6, a left subtree rooted at 3 with children 1 and 4, and a right subtree rooted at 9 with children 7 and 11. The inorder list is `[1, 3, 4, 6, 7, 9, 11]`. The successor policy extracts 7 from beneath 9 and makes 7 the new root.

The predecessor policy extracts 4 from beneath 3 and makes 4 the new root. Reading the two resulting trees gives the same six keys in the same order. The check compares the concatenation of the original subtree traversals with the list obtained by erasing 6. It makes no reference to the choice of root.

```lean
example :
    [1, 3, 4] ++ [7, 9, 11] =
    [1, 3, 4, 6, 7, 9, 11].erase 6 := by decide
```

# Turn a tree operation into list erasure

[`inorder_delete`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/12%20-%20Binary%20Search%20Trees/SearchTrees/Update.lean#L279)

```
theorem inorder_delete (side : Replacement) (x : α) (t : Tree α) (h : Valid t) :
    inorder (delete side x t) = (inorder t).erase x
```

For a valid tree over a linear order, the theorem states that traversing after deletion agrees with erasing the requested key from the traversal. The proof proceeds by tree induction. At each node it compares the target with the root. A smaller target can occur only on the left, and a larger one only on the right.

At equality the proof uses `inorder_join`. Extracting an extreme from a subtree and promoting it preserves the concatenated traversal of the two subtrees. Strict ordering rules out another copy of the root in the left subtree. Erasure therefore removes precisely the root. Since erasure yields a sublist, strict order also survives.

Equal traversals do not determine shape. Even when the remaining keys agree, different replacement choices can change the number of comparisons in a later search.

# Practice

After removing 6, how many nodes does a successful search for 4 visit under each policy? Count the root.

*Solution.* With successor replacement it visits 7, 3 and 4, for three nodes. With predecessor replacement the new root is already 4, so it visits just one.
