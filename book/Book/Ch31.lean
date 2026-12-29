import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Two Fibonacci numbers at a time" =>
%%%
tag := "ch31"
%%%

[Number-Theoretic Algorithms](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/31%20-%20Number-Theoretic%20Algorithms)

The fifth Fibonacci number is 5. If a function returns only that number, what information has it lost for the next step?

The recurrence begins with zero and one. Each later value is the sum of the preceding two. Translating that sentence directly into a function gives two recursive calls for most inputs. Asking for the fifth number requires the fourth and third, and asking for the fourth requires the third all over again.

A change to the return type makes one recursive call enough. Define the result at index `n` to be a pair containing the value at `n` and its immediate successor. The first component answers the original question. The second supplies the piece of information that the next call would otherwise have to recover. A stronger specification has led to a simpler program.

# Advance the pair

Start at (0, 1). Each step moves the second entry to the front and writes the sum of the old entries at the back. The first three updates produce (1, 1), (1, 2) and (2, 3). Two more yield (3, 5) and (5, 8). Read 5 from the first position and 8 from the second.

One more step gives (8, 13). Both new entries depend only on the old pair, so the earlier pairs may be discarded when evaluating the updates in order. Here are the recursive equations used by the chapter. Checking two adjacent pairs tests the update as well as the fifth term.

```lean
def rolling : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 =>
    let (a, b) := rolling n
    (b, a+b)

example : rolling 5 = (5, 8) ∧ rolling 6 = (8, 13) := by decide
```

# Strengthen the induction hypothesis

[`rolling_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/31%20-%20Number-Theoretic%20Algorithms/NumberTheoryAlgorithms/Fibonacci.lean#L37)

```
theorem rolling_correct (n : ℕ) : rolling n = (Nat.fib n,Nat.fib (n+1))
```

The repository defines `rolling` by recursion on a natural number. At zero the pair is definitionally equal to the first two values of `Nat.fib`. Assume that the function returns the expected two entries at index `n`. Unfold just one recursive step at the successor, then substitute that entire pair using the induction hypothesis.

The first component now agrees with the target just by projection. The second is the sum of two consecutive Fibonacci numbers, which the recurrence identifies with the value two indices ahead. If the induction hypothesis described only the first component, even the new first component would still be unknown. Proving both at once closes the step.

The pair contains two natural numbers of growing size. Counting one addition per step says little about the bit cost of adding them or the call stack of the recursive implementation.

# Practice

How can you use the same update to generate a sequence beginning with 2 and 1? Find its pair at index 4.

*Solution.* Change the initial pair to (2, 1). Four updates give (1, 3), (3, 4), (4, 7) and (7, 11).
