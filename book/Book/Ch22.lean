import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "When a BFS layer proves a distance" =>
%%%
tag := "ch22"
%%%

[Elementary Graph Algorithms](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/22%20-%20Elementary%20Graph%20Algorithms)

Two neighbors discover the same vertex during one round of breadth-first search. Does the duplicate tell us anything about its distance?

Breadth-first search keeps two lists. The seen list remembers every vertex reached so far. The active list, or frontier, contains only the most recent discoveries. Initially both lists contain the source. Expand all outgoing adjacency lists of the frontier, discard vertices already seen and remove duplicates to make the next frontier.

The useful invariant describes the seen list after round `k`. A vertex belongs to it exactly when some directed walk from the source uses at most `k` edges to reach it. Taking the difference between consecutive seen lists then reveals which vertices have shortest distance exactly `k`.

# A diamond with a return edge

From vertex 0 there are edges to 1 and 2. Vertex 1 leads to 3. Vertex 2 leads to 3 and back to 0. Finally, 3 leads to 4. The first frontier after the source is the list containing 1 and 2. Expanding it produces 3, 3 and 0.

Remove 0 because it was already seen. The two occurrences of 3 now collapse to one discovery. Vertex 3 has a two-edge walk through either predecessor and no one-edge walk from 0. One more round reaches 4. The following check performs the filtering and duplicate removal for the middle round.

```lean
example : (([3, 3, 0].filter fun x => x != 0).eraseDups)
    = [3] := by decide
```

# Subtract the previous round

[`active_iff`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/22%20-%20Elementary%20Graph%20Algorithms/GraphAlgorithms/BFS.lean#L131)

```
theorem active_iff (g : Adj n) (s v : Fin n) (k : ℕ) :
    v ∈ (stage g s k).active ↔ Walk g s v k ∧ ∀ d < k, ¬Walk g s v d
```

The supporting theorem `visited_iff` proves the seen-list invariant by induction. A new discovery extends a walk by one edge. Conversely, if a walk ends with an edge from a previously seen vertex, that edge’s destination must be seen by the next round. This holds even for an older predecessor because discoveries persist.

For a positive round, `first_seen` translates frontier membership into membership now and absence one round earlier. Apply the invariant twice. A walk within the current budget must use the whole budget, since a shorter one would contradict earlier absence. Conversely, a shortest walk of that length puts its endpoint on the frontier. The source at round zero gives the base case.

The theorem measures distance in edges. Duplicate removal preserves membership while losing information about how many shortest walks reach a vertex.

# Practice

Add a direct edge from 0 to 3. Which frontier first contains 4, and what becomes of the two later discoveries of 3?

*Solution.* Vertex 3 now appears in round one, so 4 appears in round two. Both later occurrences of 3 are removed by the seen filter.
