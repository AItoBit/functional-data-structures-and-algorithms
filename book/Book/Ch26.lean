import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A cut that proves a flow is best" =>
%%%
tag := "ch26"
%%%

[Maximum Flow](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/26%20-%20Maximum%20Flow)

A network carries five units per hour. Can you prove that a sixth unit is impossible without testing any other routing?

Draw a boundary around a set of vertices containing the source and excluding the sink. The capacity of this cut is the sum of the capacities pointing out of the set. Any feasible routing must respect that budget, even if its individual paths cross the boundary many times.

To see why, keep two columns in a ledger for each vertex. Record outgoing flow in one and incoming flow in the other. A feasible flow obeys the capacity of every directed arc, stays nonnegative and balances the two columns at every intermediate vertex. Adding the differences over the source side of the cut leaves only the source's net contribution.

# Five units through two gates

Let the source send 3 units to A and 2 to B along arcs of capacity 4 each. A sends its 3 units straight to the sink over an arc of capacity 3. B sends its 2 over another arc of capacity 2. These are the only arcs. The two intermediate ledgers balance, and the source has net outflow 5.

Placing the boundary around the source alone gives a capacity of 8, which leaves room for doubt. Move it past A and B. Both outgoing arcs now carry their full capacities. Nothing flows back across the boundary. The resulting upper bound is 5, exactly the value already achieved.

```lean
example : (3 + 2 : Nat) = 5 ∧ 5 < 4 + 4 := by decide
```

# Use the same equality twice

[`saturated_certificate`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/26%20-%20Maximum%20Flow/MaximumFlow/Network.lean#L109)

```
theorem saturated_certificate {c f : Matrix V R} {s t : V}
      (h : Feasible c f s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S)
    (forward : ∀ u ∈ S, ∀ v ∉ S, f u v = c u v)
    (backward : ∀ u ∈ S, ∀ v ∉ S, f v u = 0) :
    value f s = cutCapacity c S ∧ Maximum c f s t ∧
      ∀ T : Finset V, s ∈ T → t ∉ T → cutCapacity c S ≤ cutCapacity c T
```

The formal proof works with a finite vertex type and an ordered additive commutative group of flow values. When summing net outflow, every arc internal to the cut appears once with a plus sign and once with a minus sign. Swapping the order of the two finite sums cancels these contributions. Conservation then identifies the remaining sum with the flow value.

Each outward term is bounded by its capacity, and each inward term is subtracted. Saturated outward arcs and zero inward flow turn the bound into equality. Compare any other feasible flow with this particular cut to obtain maximality. Compare this particular flow with any other terminal cut to obtain minimality. The same equality certifies both claims.

A full outward arc can coexist with an inward return flow. Checking the outward capacities alone misses that subtraction.

# Practice

Raise the capacity from B to the sink to 4 and leave the other capacities unchanged. What is the new maximum flow?

*Solution.* Route 4 through B and keep 3 through A. The cut around the source, A and B now has capacity 7, so the new flow is optimal.
