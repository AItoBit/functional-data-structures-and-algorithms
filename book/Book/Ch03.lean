import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "One bound for two costs" =>
%%%
tag := "ch03"
%%%

[Growth of Functions](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/03%20-%20Growth%20of%20Functions)

Two stages alternate as the most expensive part of a program. Can one expression still describe their total growth?

Write `f n` and `g n` for the two costs at input size n. Their sum charges both stages. Their maximum charges just the more expensive stage at that size. The identity of that stage might depend on the parity of n, the shape of an input or a threshold built into the algorithm.

To compare growth rates, the chapter defines `BigTheta` using two fixed positive constants. For every sufficiently large input, the first function must lie between the corresponding multiples of the second, with a nonnegative lower bound. You may discard a finite initial stretch. Once the bounds start to hold, the constants must serve every remaining size.

# The expensive stage switches places

At even sizes let the first stage cost n squared and the second n. At odd sizes swap the two formulas. For n equal to 8 the costs are 64 and 8. Their sum is 72 and their maximum is 64. At size 9 the costs are 9 and 81. The sum is 90 and the maximum is 81.

In both cases the maximum sits between half the sum and the whole sum. We can check the lower bound using integer arithmetic by doubling the maximum. This avoids division and keeps the check meaningful when the sum is odd. Try the same inequalities with two equal costs to see where the factor of two comes from.

```lean
example : 64 + 8 ≤ 2 * max 64 8 ∧ max 64 8 ≤ 64 + 8 ∧
    9 + 81 ≤ 2 * max 9 81 ∧ max 9 81 ≤ 9 + 81 := by decide
```

# Find constants that survive every switch

[`max_theta_sum`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/03%20-%20Growth%20of%20Functions/Growth/Notation.lean#L69)

```
theorem max_theta_sum (hf : ∀ᶠ n in atTop, 0 ≤ f n)
      (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    BigTheta (fun n => max (f n) (g n)) (fun n => f n + g n)
```

The Lean theorem takes two real-valued functions on natural numbers and assumes each is eventually nonnegative. It chooses one half and one as its witnesses. The proof combines the two eventual hypotheses so it can reason about a single arbitrary input beyond both thresholds.

Each cost is at most the maximum. Adding those inequalities proves that the sum is at most twice the maximum. For the other direction, adding a nonnegative second cost can only increase the first. The symmetric observation bounds the second as well, hence their maximum is at most the sum. Neither step requires knowing which stage wins.

Allow persistent negative contributions and cancellation becomes possible. The functions n and minus n have sum zero while their maximum grows without bound.

# Practice

Three stages have nonnegative costs. What replaces one half as a uniform lower factor for their maximum relative to their sum? Can you increase it?

*Solution.* One third works because every term is at most the maximum. Three equal positive costs attain that ratio, so any larger factor fails.
