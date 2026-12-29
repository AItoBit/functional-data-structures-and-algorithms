import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "When Bellman-Ford can stop" =>
%%%
tag := "ch24"
%%%

[Single-Source Shortest Paths](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/24%20-%20Single-Source%20Shortest%20Paths)

A full pass over the edges leaves every distance label unchanged. Could another pass through the same edges discover a cheaper route?

Represent a tentative distance by an optional integer. The source starts at zero. Other vertices start with `none`, meaning that no route has yet supplied a finite label. Relaxing an edge extends the source endpoint’s label by the edge weight and keeps the smaller available value at the destination.

Within a pass, each edge sees the effects of earlier relaxations. This makes edge order important for the speed of convergence. A watched pass carries one extra Boolean recording whether any relaxation changed a destination. Once set, the flag remains true until the end of that pass.

# The same edges in two orders

Take an edge from S to A of weight 4, an edge from A to B of weight `-2` and a direct edge from S to B of weight 7. Scan the edge from A first, then the two edges from S. The first scan ends with A at 4 and B at 7 because A had no label when its edge was processed.

The second scan improves B to 2. The third changes nothing. With the edge from S to A first, followed by A to B and the direct edge, B reaches 2 in the very first scan. The next scan confirms stability. The small calculation checks the improvement and its repetition.

```lean
example : min (7 : Int) (4 + (-2)) = 2 ∧
    min (2 : Int) (4 + (-2)) = 2 := by decide
```

# Prove that every skipped pass is idle

[`early_first`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/24%20-%20Single-Source%20Shortest%20Paths/ShortestPaths/BellmanEarly.lean#L45)

```
theorem early_first (es : List (Arc n)) (d : Labels n) (m : ℕ) :
    (early es m d).1 = (List.replicate m ()).foldl (fun x _ => pass es x) d
```

The theorem compares the final labels from early stopping with those from a fixed number of complete passes, starting from arbitrary labels. Induct on the allowed number of scans. A watched pass computes exactly the ordinary pass’s labels. If the flag is true, apply the induction hypothesis to those new labels.

If the flag is false, no edge changed its destination. The lemma `watched_false_stable` derives stability for every edge against the original labels. A stable pass returns those labels unchanged, so induction shows that any number of additional passes also returns them. This justifies skipping the entire remaining budget.

Equality with a fixed scan budget alone gives no guarantee that the budget suffices for shortest paths. Reachable negative cycles and the final improvement test require separate arguments.

# Practice

With the slower ordering and a budget of ten scans, how many scans does early stopping save?

*Solution.* Seven. Two scans change labels, a third confirms stability, and the remaining seven would repeat the same labels.
