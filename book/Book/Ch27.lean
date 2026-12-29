import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Where the idle processors go" =>
%%%
tag := "ch27"
%%%

[Multithreaded Algorithms](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/27%20-%20Multithreaded%20Algorithms)

Three processors are available, but the next round contains only one ready task. What can that idle time tell us about progress?

Model a computation as a finite set of unit tasks ordered by precedence. A task becomes ready when all of its predecessors have finished. Two quantities give different lower bounds on completion time. Work counts all tasks. With `p` processors, the number of rounds is at least the work divided by `p`, rounded up. Span counts the tasks on a longest chain of dependencies, where even an unlimited supply of processors can finish only one member per round.

A greedy schedule fills all processor slots whenever possible. If it leaves any free, it must run every ready task. This second rule controls wasted capacity. The first member of every longest remaining chain is ready, since any unfinished predecessor would extend that chain. An underfilled round therefore shortens every longest chain.

# A four-way fork and a join

Start with a single task A. Once A finishes, B, C, D and E can run independently. A final task F requires all four. On three processors, one possible greedy run executes A, then B with C and D, then E, then F. There are six tasks and the longest chain has three members.

Four rounds offer twelve processor slots. Six do useful work. The other six arise in three underfilled rounds, with two idle slots in each. Here the bound is exact. Finishing in three rounds would require all four middle tasks to share the second round, exceeding the processor count.

```lean
example : 3 * 4 = 6 + (3 - 1) * 3 := by decide
```

# Charge each round to work or span

[`greedy_bound`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/27%20-%20Multithreaded%20Algorithms/Multithreaded/Schedule.lean#L173)

```
theorem greedy_bound {p t : ℕ} {S : Finset V} (h : Greedy p S t) :
    p*t ≤ S.card + (p-1)*span S
```

Write `p` for the processor count and `t` for elapsed rounds. The theorem bounds `p * t` by the work plus `p - 1` times the span. The integer form avoids rounding fractions of a round. Its proof follows the inductive description of the schedule, beginning with zero rounds for the empty task set.

A full batch removes exactly `p` tasks, and removing tasks cannot lengthen a chain. That pays for all slots in the round. A smaller batch is nonempty by the greedy rule and removes every ready task. The work decreases by at least one and the span by at least one. Together these changes pay for at least `1 + (p - 1)` slots. Apply the induction hypothesis to the remaining computation.

Each vertex takes one round in this model. Waiting for memory or moving data between processors requires separate costs if those effects matter.

# Practice

Use four processors on the same six tasks. What makes the new completion time optimal?

*Solution.* Run A, all four middle tasks, then F. Three rounds attain the span bound, so adding more processors cannot improve the time.
