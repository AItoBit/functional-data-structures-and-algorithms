import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Pair the keys to find both extremes" =>
%%%
tag := "ch09"
%%%

[Medians and Order Statistics](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/09%20-%20Medians%20and%20Order%20Statistics)

When a comparison reveals which of two keys is smaller, what does it also tell us about the search for the maximum?

The minimum and maximum are the two extreme order statistics. Two separate scans of a nonempty list of length n use twice as many comparisons as a single scan for the minimum, for a total of twice n minus two. Pairing the keys lets us reuse information that separate scans throw away.

Compare two fresh keys with each other. Only their smaller value can improve the current minimum, and only their larger value can improve the current maximum. Comparing those two candidates with the corresponding running extremes brings the total to three comparisons per additional pair. Equal keys cause no difficulty when the goal is to return the extreme values.

# Seven keys in three pairs and a singleton

For `[8, 3, 6, 2, 9, 4, 5]`, the recursive procedure uses the final 5 as both extremes without a comparison. Process the pair `(9, 4)` next. Ordering that pair and comparing its two candidates with 5 gives the interval from 4 to 9 after three comparisons.

The pair `(6, 2)` lowers the minimum to 2 and leaves the maximum at 9. The pair `(8, 3)` changes neither bound. Each costs another three comparisons, giving nine in all. Two separate scans would have used twelve. The check below verifies the two updates in the last pair and the closed count for seven keys.

```lean
example : min (min 8 3) 2 = 2 ∧ max (max 8 3) 9 = 9 ∧
    (3 * 7 + 1) / 2 - 2 = 9 := by decide
```

# Return witnesses as well as bounds

[`both_spec`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/09%20-%20Medians%20and%20Order%20Statistics/OrderStats/Extrema.lean#L72)

```
theorem both_spec (xs : List α) (hne : xs ≠ []) :
    ∃ l u, both xs = some (l,u,cost xs.length) ∧ l ∈ xs ∧ u ∈ xs ∧
      ∀ a ∈ xs, l ≤ a ∧ a ≤ u
```

For a nonempty list over a linearly ordered type, the theorem supplies two values that actually occur in the list. Every input lies between them. Membership is essential because arbitrarily wide bounds could enclose all the data without identifying either extreme. The same theorem specifies the exact comparison count in the returned triple.

A singleton starts with zero comparisons and a pair with one. For a longer list, apply the recursive result to the tail after removing two keys. Each new extreme is chosen from a tail witness or one of the two keys, preserving membership. The ordering of the pair handles both new bounds. The cost recurrence adds three for the two extra elements.

The cost counts key comparisons. The return type records values and a count, leaving the choice of a particular position among tied extrema unspecified.

# Practice

Add an eighth key. Why does the count rise by just one, even though incorporating another full pair usually costs three?

*Solution.* The final singleton becomes a two-key base case costing one comparison. The three earlier pairs still cost nine, giving ten comparisons for eight keys.
