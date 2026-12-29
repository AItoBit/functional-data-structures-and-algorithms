import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "From clique to cover in two complements" =>
%%%
tag := "ch34"
%%%

[NP-Completeness](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/34%20-%20NP-Completeness)

Can a set of three mutually adjacent vertices in a five-vertex graph certify that two vertices suffice to cover a different graph?

A clique requires an edge between every two distinct members. An independent set requires the absence of all those edges. Complementing a simple graph exchanges these properties by reversing adjacency for distinct vertices while keeping loops absent. The vertex set stays exactly the same during this first operation.

Now keep the graph fixed and complement a set of vertices. If the old set is independent, every edge must have at least one endpoint outside it. Those outside vertices therefore form a vertex cover. Conversely, if they cover all edges, no edge can lie entirely inside the old set. Combining the two equivalences turns a large clique into a small cover in the complementary graph.

# A triangle with a tail

Take vertices A, B, C, D and E. Draw the triangle AB, AC, BC and add edges CD and DE. The first three vertices form a clique. Of the ten possible unordered pairs, five remain in the complement. They are AD, AE, BD, BE and CE.

Every remaining edge touches D or E, so these two vertices cover the complement. For the reverse direction, remove D and E from that complementary graph. The remaining vertices have no edges between them. Reverse adjacency again and the triangle reappears. If a different graph on five vertices offered a clique of four, its leftover vertex would meet the same cover budget with room to spare.

```lean
example : 3 ≤ 4 ∧ (5 - 4 : Nat) ≤ 5 - 3 := by decide
```

# Why the threshold needs a hypothesis

[`clique_to_cover`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/34%20-%20NP-Completeness/NPCompleteness/GraphReductions.lean#L56)

```
theorem clique_to_cover (G : Graph V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∃ S, Clique G S ∧ k ≤ S.card) ↔
      ∃ S, Cover G.complement S ∧ S.card ≤ Fintype.card V-k
```

The theorem assumes a finite vertex type with decidable equality, a symmetric loopless graph and a requested size `k` at most the vertex count `n`. Its proof transports a particular witness through the two equivalences. A finite set and its complement have cardinalities summing to `n`, so a set of size at least `k` leaves at most `n - k` vertices.

For the reverse implication, begin with a cover of the complementary graph within that budget. Its complement is independent there and therefore a clique in the original graph. Taking a set complement twice recovers the starting set. The same cardinality equation supplies the lower bound on the clique size.

This equivalence establishes which instances have witnesses. A polynomial-time reduction also needs a bound on the computation that produces the encoded target instance.

# Practice

Why can natural-number subtraction break the statement when `k` exceeds `n`? Try a complete graph on two vertices with `k` equal to 3.

*Solution.* No clique has three members. The complementary graph has no edges and admits the empty cover. Natural subtraction truncates 2 minus 3 to zero, so that cover meets the computed budget.
