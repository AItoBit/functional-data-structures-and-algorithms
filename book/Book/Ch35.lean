import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A matching pays for a vertex cover" =>
%%%
tag := "ch35"
%%%

[Approximation Algorithms](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/35%20-%20Approximation%20Algorithms)

What can a single pass through an edge list guarantee about the size of the cover it produces?

Start with an empty set of vertices and an empty list of chosen edges. When an edge arrives, skip it if either endpoint already belongs to the cover. Otherwise record the edge and add both endpoints to the cover. The first structure is the answer. The second records evidence about how small any answer could possibly be.

Each chosen edge uses two fresh vertices, so the chosen edges form a matching. Any cover must contain at least one endpoint from each of these edges. Since their endpoints are disjoint, one vertex cannot do that job twice. The algorithm spends two vertices for each unit of this lower bound, giving a factor of two.

# The order of a four-vertex path

Present the edges AB, BC and CD in that order. The first edge puts A and B into the cover. The second already touches B, so the scan moves on. The third has two fresh endpoints and puts C and D into the cover. The recorded matching consists of AB and CD.

The output has four vertices. Every cover needs at least two because of the recorded matching, and B together with C covers the entire path. The ratio is exactly two. Present BC first instead. Its endpoints already meet both outer edges, so this time the algorithm returns an optimal cover. This list model checks both orders. The project uses a finite set for the cover.

```lean
def coverScan (edges : List (Nat × Nat)) : List Nat :=
  edges.foldl (fun vs e =>
    if vs.contains e.1 || vs.contains e.2 then vs
    else e.1 :: e.2 :: vs) []

example : coverScan [(0,1),(1,2),(2,3)] = [2,3,0,1] ∧
    coverScan [(1,2),(0,1),(2,3)] = [1,2] := by decide
```

# Compare against an arbitrary cover

[`two_approx`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/35%20-%20Approximation%20Algorithms/ApproximationAlgorithms/VertexCover.lean#L162)

```
theorem two_approx [DecidableEq V] (E : List (Edge V))
    (simple : ∀ e ∈ E, e.1 ≠ e.2) (C : Finset V) (c : Covers C E) :
    Covers (compute E).cover E ∧ (compute E).cover.card ≤ 2*C.card
```

The theorem assumes decidable vertex equality and distinct endpoints on each input edge. Induction through the fold maintains three facts. The cover consists exactly of endpoints of chosen edges, the chosen edges are pairwise disjoint, and the cover size equals twice their count. A separate argument shows that every processed edge stays covered as the vertex set grows.

Take any competing cover. Each chosen edge came from the input, so this competitor also covers the matching. For the first matched edge, select one endpoint in the competitor and erase it. Disjointness ensures that the remaining edges still have representatives. Induction bounds the matching length by the competitor's size. Doubling finishes the comparison without needing to compute an optimum.

The proof counts vertices. With unequal vertex weights, selecting both endpoints of a single edge could include an arbitrarily expensive one.

# Practice

On a star with five leaves, how many vertices does the scan choose? Does the input order affect the ratio?

*Solution.* The first edge adds the center and one leaf. All later edges touch the center. The center alone suffices, so every ordering gives ratio two.
