import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The queue with one spare slot" =>
%%%
tag := "ch10"
%%%

[Elementary Data Structures](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/10%20-%20Elementary%20Data%20Structures)

A circular buffer has five cells and four waiting items. Why might the next enqueue report overflow?

Keep two indices. The head points to the next item to remove and the tail points to the next cell to write. Both move forward around a ring. To recover the logical queue, start at the head and stop just before the tail. Equal indices describe an empty queue. A full revolution would also make the indices equal, so this representation reserves one slot.

The forward distance measures how many items are live. When the head is at or before the tail, subtract the head from the tail. Otherwise count the cells from the head to the end and add the tail index. With both indices in range, the distance is strictly smaller than the number of cells.

# Read across the end of the array

Use five cells numbered 0 through 4. With head 3 and tail 1, the live positions are 3, 4 and 0. Suppose they hold 12, 15 and 18. The logical queue reads `[12, 15, 18]`, even if stale values remain in positions 1 and 2.

Enqueue 21 at position 1 and advance the tail to 2. The queue now has four items. Advancing the tail once more would reach the head at 3, so the next enqueue must fail. The check computes the physical positions of the four live items by wrapping offsets around the ring. Removing 12 will advance the head to 4 and free room for another insertion.

```lean
example :
    [0, 1, 2, 3].map (fun i => (3 + i) % 5) =
    [3, 4, 0, 1] := by decide
```

# Transfer a proof from a deque

[`enqueue_spec`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/10%20-%20Elementary%20Data%20Structures/Elementary/Queue.lean#L65)

```
theorem enqueue_spec {n : ℕ} (s : State α) (h : Valid n s) (x : α)
    (ok : advance n s.tail ≠ s.head) :
    ∃ t, enqueue n s x = .ok t ∧ Valid n t ∧ contents n t = contents n s ++ [x]
```

Assume the head and tail are in range and advancing the tail will miss the head. The theorem supplies a successful new state with valid indices. Its logical contents are exactly the old contents followed by the new item. This list equation captures the order observed by a client.

The proof views the queue as a deque whose size is the forward distance. The deque already has a verified push at the back. Two arithmetic facts identify the resulting states. Addressing the old head at the old distance reaches the tail, and advancing a permitted tail increases the distance by one. The deque's contents equation now applies directly.

A one-cell queue of this design is always empty and rejects every insertion. The chapter also models a deque with an explicit size that can use every cell.

# Practice

After removing 12 from the four-item queue, enqueue 24. Give the new indices, logical contents and next item to leave.

*Solution.* The head is 4. Writing 24 at position 2 advances the tail to 3. The contents are `[15, 18, 21, 24]`, with 15 next to leave.
