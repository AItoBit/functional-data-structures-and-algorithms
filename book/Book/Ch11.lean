import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Why a deleted slot still matters" =>
%%%
tag := "ch11"
%%%

[Hash Tables](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/11%20-%20Hash%20Tables)

Deleting a key can make another key disappear from a search even when the second key never moves.

In open addressing, each key has a schedule of table positions to inspect. Lookup succeeds at a matching key and stops unsuccessfully at an empty slot or the end of the schedule. The first empty slot acts as evidence that there is no need to look farther. That evidence must remain valid as the table changes.

For each stored key, its position must be reachable along its own schedule without first encountering an empty slot. Deletion threatens this invariant because several searches may pass through the same position. A third slot state, `deleted`, keeps those paths open. Insertion can reuse a deleted slot while lookup knows to continue past it.

# Three keys with one starting point

Use five slots and start each search at the key modulo 5. Probe successive slots with wraparound. Keys 7, 12 and 17 all start at 2. Inserting them in that order fills positions 2, 3 and 4. A search for 17 reads all three positions before succeeding.

Delete 12. Clearing position 3 to `empty` would make the next search for 17 stop there. Marking it `deleted` lets the search reach position 4. The check records the shared starting point and the full probe schedule. A later insertion of 22 can reuse position 3 without closing the path to 17.

```lean
example : [7, 12, 17].map (fun x => x % 5) = [2, 2, 2] ∧
    (List.range 5).map (fun i => (2 + i) % 5) =
    [2, 3, 4, 0, 1] := by decide
```

# Keep every surviving path open

[`delete_valid`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/11%20-%20Hash%20Tables/HashTables/OpenAddress.lean#L176)

```
theorem delete_valid [DecidableEq α] (probes : Schedule m α) (T : Table m α)
    (valid : Valid probes T) (k : α) : Valid probes (delete probes T k).1
```

The theorem assumes decidable key equality and a table satisfying reachability for its given schedules. A failed search leaves the table unchanged. A successful search replaces exactly the found slot with `deleted`. Any key still present must occupy a different slot, so its old reachability proof is available.

The useful lemma is monotonicity of reachability. If every formerly nonempty position stays nonempty, any path that reached its target before the update still reaches it now. Induction follows the path one probe at a time. Since a deletion marker counts as nonempty, the update meets the lemma's hypothesis for every surviving key.

Correct lookup can coexist with long searches. A table full of deletion markers contains no keys, yet an unsuccessful lookup can read its entire schedule.

# Practice

Immediately after deleting 12 and before inserting 22, how many reads does a search for 27 make? Assume slots 0 and 1 have always been empty.

*Solution.* It reads 7 at position 2, the marker at 3, then 17 at 4. Position 0 is empty and ends the search on the fourth read.
