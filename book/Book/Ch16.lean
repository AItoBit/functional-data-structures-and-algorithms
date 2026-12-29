import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The first job in a greedy schedule" =>
%%%
tag := "ch16"
%%%

[Greedy Algorithms](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/16%20-%20Greedy%20Algorithms)

A meeting room can host a short workshop now or a longer event later. Which choice leaves room for the greatest number of bookings?

Give each job a start and a finish time. Two consecutive jobs can meet at an endpoint. Sort by increasing finish time and scan once, keeping the time `t` at which the room becomes free. Skip any job that starts before `t`. Accept the first remaining job and advance `t` to its finish.

The crucial comparison involves the first job in a competing schedule. If the greedy job ends no later than that first job, every later booking in the competitor still fits after the greedy choice. This lets us compare two shorter schedules with a shared starting time. Ties in finish time cause no trouble because either choice leaves the same room availability.

# A change of opening booking

The requests are A from 0 to 5, B from 1 to 3, C from 3 to 4, D from 4 to 7 and E from 7 to 8. Starting at time zero, the scan sees B and accepts it. C begins exactly when B ends. A is now too early, and both D and E fit.

A competitor could book A and E. Replacing A with B preserves E because B finishes by 5. It also exposes enough space for C and D. The proof only needs the preservation step. The following scan uses pairs of start and finish times, in finish order. It checks the entire schedule.

```lean
def bookJobs (t : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | j :: js => if t ≤ j.1 then j :: bookJobs j.2 js
               else bookJobs t js

example : bookJobs 0 [(1,3),(3,4),(0,5),(4,7),(7,8)] =
    [(1,3),(3,4),(4,7),(7,8)] := by decide
```

# Induct on the remaining requests

[`opt`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/16%20-%20Greedy%20Algorithms/Greedy/Activity.lean#L56)

```
theorem opt (t : ℕ) (xs ys : List Job)
    (hs : FinishSorted xs) (hy : ys.Sublist xs) (hc : Compatible ys)
    (he : Eligible t ys) : ys.length ≤ (select t xs).length
```

The input to `opt` is sorted by finish time. The competing list must be a sublist, be pairwise compatible in chronological order and start no earlier than the current threshold. If the first request is too early, eligibility excludes it from the competitor as well. The induction hypothesis applies with the original threshold.

If the scan accepts the head, the competitor may use it, skip it or be empty. When it skips the head but uses a later job, sortedness supplies the finish-time comparison needed for the exchange. The competitor’s tail remains eligible at the new threshold. Adding one job back to both lengths proves the desired inequality.

The conclusion compares counts. A separate feasibility lemma uses positive job lengths. A weighted objective can reward one long booking more than several short ones.

# Practice

Let A pay 10 and every other job pay 2. Which schedule maximizes revenue?

*Solution.* A and E pay 12. A overlaps B, C and D. Omitting A allows at most four jobs, worth only 8 in total.
