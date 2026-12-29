import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "One more stop on the route" =>
%%%
tag := "ch25"
%%%

[All-Pairs Shortest Paths](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/25%20-%20All-Pairs%20Shortest%20Paths)

A ticket from A to D costs 11. How much could you save if you were allowed to change trains at B and C?

Floyd-Warshall answers the same question for every ordered pair of stations. Start with direct fares and a zero cost for staying put. Admit one transfer station at a time. After each round, an entry describes journeys whose intermediate stops all come from the stations admitted so far. Both endpoints remain unrestricted.

The code stores an optional integer in each cell. A missing journey has value `none`. Joining two legs requires both to exist, while choosing the cheaper of two offers needs only one. This distinction lets negative fares coexist with unavailable routes. A large integer standing in for infinity would be dangerous here because a discount could turn it into an apparently affordable fare.

# The second transfer

Take four directed fares. The direct A to D fare is 11. Going from A to B costs 5, B to C costs −2, and C to D costs 4. All other direct journeys between different stations are unavailable. Admit B first. This creates an A to C journey for 3 but leaves A to D unchanged because B has no direct connection to D.

Now admit C. The A to C entry already includes the discount, so the candidate for A to D costs 3 + 4. Taking the smaller of 11 and 7 saves 4. In the implementation the pivot list is folded from the right. The list `[C, B]` therefore gives precisely this order.

```lean
example : min (11 : Int) ((5 + (-2)) + 4) = 7 := by decide
```

# Why one split suffices

[`recurrence_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/25%20-%20All-Pairs%20Shortest%20Paths/AllPairs/Floyd.lean#L145)

```
theorem recurrence_correct [DecidableEq α] (w : Weights α)
      (nonneg : NoNegativeClosed w)
    (ps : List α) (a b : α) (d : ℤ) :
    AtMost (recurrence w ps a b) d ↔ Lower w ps a b d
```

Fix an integer budget. The theorem says that the stored cost fits the budget exactly when some allowed walk does. This formulation also handles missing entries. No integer budget can make a missing route affordable. For the empty pivot list, the only possibilities are a single edge and the empty walk.

Induct on the pivot list. An allowed walk may visit the new station several times. Under the hypothesis that every closed walk has nonnegative weight, deleting the portion between two visits can only improve the fare. The remaining walk either uses the old stations alone or splits into two old journeys at the new station. The induction hypothesis applies separately to both legs. Conversely, joining those legs constructs an allowed walk.

If a negative closed walk lies on the route, repeated visits can drive the cost below every integer. The deletion step then fails.

# Practice

Admit C first in the same network. Which new journey makes the final fare of 7 possible?

*Solution.* C gives B a route to D for −2 + 4 = 2. Admitting B then joins the fare of 5 to this fare of 2.
