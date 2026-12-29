import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Paying for a table resize" =>
%%%
tag := "ch17"
%%%

[Amortized Analysis](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/17%20-%20Amortized%20Analysis)

The fifth insertion into a growing table can cost five units by itself. How can a budget of three units per update cover every sequence?

Use a table that doubles its capacity on insertion into a full nonempty table. An ordinary insertion costs one unit. A growing insertion also copies each existing entry. Deletion shrinks the table only after occupancy falls below one quarter, leaving room between expansion and contraction. The last deletion returns to zero capacity.

The proof assigns a potential to each state. With `n` entries and capacity `c`, the doubled potential is the larger of `4*n - 2*c` and `c - 2*n`, using natural subtraction. Doubling avoids fractions. A half-full table has zero potential. Toward either extreme the potential rises, storing credit for a future copy.

# A costly fifth insertion

Starting empty, five successive insertions produce capacities 1, 2, 4, 4 and 8. Their actual costs are 1, 2, 3, 1 and 5. Together they cost 12. The budget of 15 leaves three units, even though the final insertion by itself exceeds its allowance.

Immediately before that insertion the state is four entries in four slots. Its doubled potential is 8. The next state has five entries in eight slots and doubled potential 4. Spending five units of work releases two units of potential, leaving exactly three to charge. The arithmetic below uses the doubled values throughout.

```lean
example : 2 * 5 + max (4 * 5 - 2 * 8) (8 - 2 * 5) =
    max (4 * 4 - 2 * 4) (4 - 2 * 4) + 6 := by decide
```

# Cancel the intermediate balances

[`initially_empty`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/17%20-%20Amortized%20Analysis/Amortized/DynamicTables.lean#L108)

```
theorem initially_empty (ops : List Op) : (run ⟨0,0⟩ ops).2 ≤ 3*ops.length
```

For a valid state the entry count fits in capacity, and capacity is at most four times the count. Each move preserves validity. The local charge inequality says twice the actual work plus the next potential is bounded by the current potential plus six. A deletion even admits four in place of six.

Induct over the list of moves, allowing any valid starting state. The potential produced by the first move is the initial potential in the bound for the remaining moves. It cancels on combining the two inequalities. Starting empty removes the initial term. Dropping the nonnegative final term and dividing by two gives the claimed budget.

This bound counts the modeled table operations. It permits costly individual updates and makes no assumption about a probability distribution over requests.

# Practice

After the five insertions, how many deletions first trigger a contraction, and what does that deletion cost?

*Solution.* Four deletions. Two entries in eight slots still meet the threshold. Removing one more halves capacity to four and costs two units, one for removal and one for copying.
