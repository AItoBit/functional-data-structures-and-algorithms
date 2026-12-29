import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "How many levels can a B-tree afford?" =>
%%%
tag := "ch18"
%%%

[B-Trees](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/18%20-%20B-Trees)

A page can hold many keys. How few keys would it take to allow a third page visit along a root-to-leaf search?

Let `t` be the minimum degree of a B-tree. Each page holds at most `2*t - 1` keys. A nonroot page needs at least `t - 1` keys, while a nonempty root may hold just one. An internal page with `k` keys has exactly `k + 1` children. Every leaf lies at the same depth.

These rules are strong enough to bound height before we even assign keys to pages. The Lean type `Shape` stores a key count and a list of child shapes. Its validity predicate takes a flag for the root and a height in edges. At height zero it requires no children. A positive height passes the same smaller height to every child.

# Seventeen keys at degree three

Take `t = 3` and aim for height two. Use the smallest possible root, with one key and two children. Each child needs at least two keys and therefore at least three children of its own. This gives six leaves, each holding at least two keys.

The minimum total is 1 + 4 + 12, or 17 keys. A search reaching a leaf visits three pages in this shape. Sixteen keys cannot sustain that height. Seventeen keys permit it, although a denser arrangement can still be shorter. The check compares the level count with the closed expression for the minimum.

```lean
example : 1 + 2 * 2 + 6 * 2 = 2 * 3 ^ 2 - 1 := by decide
```

# Add one to the subtree count

[`height_bound`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/18%20-%20B-Trees/BTrees/Bounds.lean#L125)

```
theorem height_bound (t : ℕ) (ht : 2 ≤ t) (h : ℕ) (s : Shape)
    (valid : Valid t true h s) :
    h ≤ Nat.log t ((s.count+1)/2)
```

The useful quantity is the number of keys plus one. At an internal page that quantity equals the sum of the same quantity over its children. The extra ones contributed by the children exactly account for the parent’s keys plus one. This identity removes a subtraction at each induction step.

The lemma `lower` proves that a nonroot subtree of height `h` contributes at least `t^(h+1)` in this accounting. The root needs only two children, giving at least `2*t^h` for the entire tree. When `t` is at least two, applying the logarithm to base `t` and rounding down converts the exponential inequality into a height bound.

The height theorem assumes a valid nonempty shape. It gives a bound on levels, leaving in-page comparisons and the effect of caching to separate models.

# Practice

At minimum degree 4, how many keys are necessary to reach height three?

*Solution.* The minimum is `2 * 4^3 - 1`, or 127 keys. A root with two children and minimum occupancy everywhere below it attains the bound.
