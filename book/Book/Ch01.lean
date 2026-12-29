import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "When has a sort finished?" =>
%%%
tag := "ch01"
%%%

[The Role of Algorithms in Computing](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/01%20-%20The%20Role%20of%20Algorithms%20in%20Computing)

A sorter returns the empty list on every input. Which part of the usual sorting contract catches the bug?

Every pair of entries in an empty list is in the right order. To rule out that answer on nonempty inputs, ask for a permutation as well. This accounts for each occurrence, so a sorter cannot quietly drop a duplicate. The chapter packages these two tests in `SortingProblem`, a relation between an input and a proposed output.

A relation lets us describe the answer before choosing a procedure. To describe execution, give a machine a state and a deterministic step. Each step either produces the next state or returns an answer. The interpreter `run` spends one unit of fuel to inspect each step. Exhausting the budget yields `none`. A successful return yields `some` of the answer, even when the answer itself is an empty list.

# Three insertions and a return

Start with pending keys `[3, 1, 3]` and an empty accumulator. Each step takes the first pending key and merges its singleton list into the ordered accumulator. The accumulator becomes `[3]`, then `[1, 3]`, then `[1, 3, 3]`. Both copies of the largest key survive the last merge.

After three steps the pending list is empty. The interpreter still needs a fourth step to inspect that state and return the accumulator. With only three units of fuel it reports `none` even though the data are already in final order. This natural-number version combines the step and its interpreter. It tests both budgets and the duplicate.

```lean
def insertRun :
    Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, [], acc => some acc
  | k+1, x :: xs, acc =>
    insertRun k xs
      (List.merge [x] acc (fun a b => decide (a ≤ b)))

example : insertRun 3 [3,1,3] [] = none ∧
    insertRun 4 [3,1,3] [] = some [1,3,3] := by
  simp [insertRun, List.merge]
```

# Induct on the work still pending

[`insertionRun`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/01%20-%20The%20Role%20of%20Algorithms%20in%20Computing/Role/Algorithms.lean#L109)

```
theorem insertionRun (pending done : List α) (hs : done.Pairwise (· ≤ ·)) :
    ∃ ys, run insertionStep (pending.length + 1) (pending, done) = some ys ∧
      SortingProblem (pending ++ done) ys
```

For a linearly ordered element type, the theorem allows any already ordered accumulator. It promises a successful run with one more unit of fuel than the length of the pending list. Its sorting contract covers the pending list concatenated with the accumulator. This stronger claim lets the induction hypothesis apply after the accumulator changes.

In the empty case the machine returns the accumulator immediately. Otherwise a singleton merge preserves order, so the recursive claim applies to the remaining keys. Its permutation guarantee accounts for the new accumulator. Compose that permutation with the merge permutation and move the inserted key back across the pending tail to recover the original input.

Fuel counts machine transitions. A single transition can compare a key against many entries, so the linear fuel allowance gives no linear bound on comparisons.

# Practice

With pending keys `[2]` and accumulator `[1, 4]`, what do budgets of one and two return? Which precondition would fail for `[4, 1]`?

*Solution.* One unit produces `none`. Two return `some [1, 2, 4]`. The alternative accumulator violates the required pairwise order before the first step.
