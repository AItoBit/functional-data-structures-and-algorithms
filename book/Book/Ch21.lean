import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Whose representative should change?" =>
%%%
tag := "ch21"
%%%

[Data Structures for Disjoint Sets](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/21%20-%20Data%20Structures%20for%20Disjoint%20Sets)

When two disjoint sets merge, a direct pointer to the representative makes future lookups cheap. How many pointers have to change today?

Give each group a list of members and a cached size. A second table maps each element to its group representative. If two elements already have the same representative, union leaves the state alone. Otherwise one list joins the other and every member of the absorbed list must receive a new representative.

Always absorb the smaller list. On a tie, the implementation retains the first operand’s representative. The reason for this policy becomes clear if we follow a single element. Whenever its pointer changes, its new group has at least twice the size of its old group. Between changes its group may grow even further.

# Follow the last element through three merges

Start with eight singletons numbered 0 through 7. Merge consecutive pairs, keeping the smaller representative in each tie. The four merges rewrite four pointers in total. Merge the groups of 0 and 2, then those of 4 and 6. Those two operations rewrite two pointers each.

Finally merge the two groups of four, retaining representative 0. Four pointers change again. The total is twelve rewrites. Element 7 accounts for three of them, moving from 7 to 6 to 4 to 0 as its group grows through sizes 1, 2, 4 and 8. Element 0 never changes representative.

```lean
example : 4 * min 1 1 + 2 * min 2 2 + min 4 4 = 12 := by
  decide
```

# Give each merge a numerical budget

[`charge`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/21%20-%20Data%20Structures%20for%20Disjoint%20Sets/DisjointSets/WeightedList.lean#L112)

```
theorem charge (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a*Nat.log 2 a + b*Nat.log 2 b + min a b ≤ (a+b)*Nat.log 2 (a+b)
```

A group of positive size `a` receives a budget equal to `a` times the floor of its base-two logarithm. For positive sizes `a` and `b` with `a ≤ b`, the merged size is at least twice `a`. The rounded logarithm for that side rises by at least one. For the other side it cannot decrease.

Multiplying those comparisons by the corresponding sizes covers the two former budgets plus the smaller size. This is the local inequality in `charge`. Induction on a binary history of singleton creations and merges then bounds the total rewrite count by the final group’s budget. The eight-element history has budget 24, leaving considerable slack.

The exact rewrite count for an executable merge assumes valid group lookups and accurate cached sizes. The history bound charges representative rewrites and omits the cost of rebuilding persistent lists.

# Practice

Instead, grow one group by attaching seven singletons in succession. How many pointers change under the smaller-list rule?

*Solution.* Seven. Every merge absorbs a singleton, so each rewrites one pointer. The first tie can change which representative survives without changing the cost.
