import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Put a price on every constraint" =>
%%%
tag := "ch29"
%%%

[Linear Programming](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/29%20-%20Linear%20Programming)

A workshop earns 3 per chair and 2 per stool. How can the manager prove that a plan earning 10 is unbeatable?

A linear program describes production amounts by nonnegative variables. Each row of its constraint matrix records how much of one resource each product consumes. The objective assigns a reward to each product. With a budget for every resource, the workshop wants a feasible combination with the greatest total reward.

The dual problem asks for nonnegative prices on resources. For each product, the priced value of what it consumes must cover the reward it earns. If those tests pass, the value of all available resources bounds the earnings of every feasible plan. A price vector can therefore serve as a short, independently checkable certificate.

# Labor and timber

Let `x` count chairs and `y` count stools. Each item needs one labor hour. A chair needs two boards and a stool needs one. Four hours and six boards are available. The plan with two chairs and two stools uses exactly four hours and six boards, earning 3 times 2 plus 2 times 2, or 10.

Price an hour at 1 and a board at 1. A chair consumes resources worth 3 and a stool consumes resources worth 2, covering their respective rewards. The entire resource stock is worth 4 + 6 = 10. This proves optimality even if the workshop were allowed to sell fractional items.

```lean
example : 2 + 2 = 4 ∧ 2 * 2 + 2 = 6 ∧
    3 * 2 + 2 * 2 = 1 * 4 + 1 * 6 := by decide
```

# From prices to a universal bound

[`certificates`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/29%20-%20Linear%20Programming/LinearProgramming/Standard.lean#L62)

```
theorem certificates {P : Program m n K} {x : n → K} {y : m → K}
    (hx : P.Feasible x) (hy : P.DualFeasible y) (eq : P.c ⬝ᵥ x = y ⬝ᵥ P.b) :
    P.Optimal x ∧ ∀ z, P.DualFeasible z → y ⬝ᵥ P.b ≤ z ⬝ᵥ P.b
```

The formal model uses finite sets of products and resources over an ordered field. Multiply each product's price inequality by its production amount and sum. Nonnegative amounts preserve the inequality. Exchanging the two finite sums groups consumption by resource instead of product. Multiply each resource constraint by its nonnegative price to bound the result by the total value available.

This argument gives weak duality for any feasible pair. Now assume one pair achieves equal values. Keep its prices fixed and vary production to see that no plan earns more. Then keep production fixed and vary the prices to see that no valid prices give a smaller upper bound. The theorem returns both conclusions.

The equality certificate needs two feasible inputs. It does not establish that a search procedure always finds them or that equal values exist for every instance.

# Practice

Are prices of 2 per hour and 1 per board valid? Can they certify the same plan by equality?

*Solution.* They value each chair at 4 and each stool at 3, so they are valid. The total budget is priced at 14, leaving a gap of 4.
