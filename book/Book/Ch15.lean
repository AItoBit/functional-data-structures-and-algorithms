import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Rod cutting with a witness" =>
%%%
tag := "ch15"
%%%

[Dynamic Programming](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/15%20-%20Dynamic%20Programming)

A buyer asks for a cutting plan that earns the best price. A table of maximum revenues answers only half the request.

Give every positive piece length an integer price. The entire rod must be used. A row for length `n` holds both the best revenue and a list of positive lengths summing to `n`. The zero row stores an empty list and revenue zero. These choices let us represent an uncut rod in exactly the same way as a rod split into many pieces.

To fill a positive row, choose a shorter remaining length `j`. Prepend a piece of length `n - j` to the stored list for `j` and add its price to that row’s revenue. The shorter list can be shared because prepending never changes its contents. Compare all the resulting rows, carrying the winning list along with its price.

# Selling four units in two pieces

Suppose lengths 1 through 4 fetch 2, 6, 7 and 11 coins respectively. The first two positive rows earn 2 and 6. For length 3 the whole piece earns 7, while a unit and a pair earn 8. Either ordering of those two pieces witnesses the same value.

For length 4, try first pieces of lengths 1, 2, 3 and 4. The totals are 2 + 8, 6 + 6, 7 + 2 and 11 + 0. The two pairs win. This small check verifies both the amount of material used and the comparison against every candidate total in this row.

```lean
example : 2 + 2 = 4 ∧
    6 + 6 = max (2 + 8) (max (6 + 6) (max (7 + 2) 11)) := by
  decide
```

# Compare with an arbitrary cutting plan

[`choose_spec`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/15%20-%20Dynamic%20Programming/DynamicProgramming/Rod.lean#L98)

```
theorem choose_spec (p : ℕ → ℤ) (n : ℕ) (a : Array Row)
    (ih : ∀ j ≤ n, Optimal p j (get a j)) : Optimal p (n+1) (choose p n a)
```

Assume every shorter row satisfies `Optimal`. First show that each candidate uses the right length and earns its recorded value. A lemma about the maximum fold says the winner actually occurs among the candidates. This passes both properties to the chosen row.

For optimality, take any feasible plan for the new length. Its first piece is positive, so the tail is shorter and the table already contains an optimal plan for its length. Replacing that tail can only improve the revenue. The resulting candidate was compared by the fold, so the chosen row earns at least as much. The argument covers every feasible competitor in one step.

The recurrence assumes additive piece prices. A charge per cut changes the value of a split and needs a separate recurrence.

# Practice

At what nonnegative charge per cut does the whole four-unit piece first tie the best split?

*Solution.* One coin. The two pairs need one cut, bringing 12 down to 11. All other split plans already earned at most 10 before fees.
