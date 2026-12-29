import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Preserve the order inside each bucket" =>
%%%
tag := "ch08"
%%%

[Sorting in Linear Time](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/08%20-%20Sorting%20in%20Linear%20Time)

Two sorted outputs list exactly the same keys. How could you tell which sorter respected the arrival order of tied records?

Give every record a key in `Fin k`, the type of natural numbers strictly below k. With that bound in hand, a sorting procedure can use a key as a bucket index. A vector holds one list per key. Reading the lists in increasing index order places every smaller key before every larger one.

Stability asks a finer question. Pick a key and filter both input and output to keep only records carrying that key. The two filtered lists must agree entry for entry. This test sees the payload of each record, so it can detect reversed ties that a comparison of key sequences would miss. It also works for keys whose buckets stay empty.

# Why the traversal runs backwards

Encode the key as the tens digit of each record in `[21, 10, 22, 11, 23]`. Gather the tail before processing the head and prepend each record to its bucket. We encounter 23 first, then 11, then 22. At this point bucket 2 holds `[22, 23]` and bucket 1 holds `[11]`.

Prepending 10 and then 21 finishes the two buckets. With three buckets, index 0 contributes nothing. The result is `[10, 11, 21, 22, 23]`. The check builds all three buckets and tests the full output, including the order within each tie. A forward traversal with the same prepend operation would have reversed their order.

```lean
def byTens (xs : List Nat) : List Nat :=
  let buckets := xs.foldr (fun x (b : Array (List Nat)) =>
    b.modify (x / 10) (fun ys => x :: ys)) #[[], [], []]
  buckets.toList.flatten

example : byTens [21,10,22,11,23] = [10,11,21,22,23] := by decide
```

# Reduce the whole sort to one bucket

[`filter_sort`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/08%20-%20Sorting%20in%20Linear%20Time/Linear/Count.lean#L58)

```
theorem filter_sort (key : α → Fin k) (xs : List α) (j : Fin k) :
    (sort key xs).filter (fun x => decide (key x = j)) =
      xs.filter (fun x => decide (key x = j))
```

The proof starts with `gather_eq`. For every index the stored list equals the corresponding filter of the input. Induction establishes this fact because adding a record changes just its own bucket and puts it first there. That is exactly how filtering acts on a list with a newly added head.

Now filter the concatenated output for a chosen key. Every other bucket vanishes because its records have a different key. The increasing enumeration of `Fin k` visits the chosen bucket once and contains no duplicate indices. Its contents therefore survive unchanged. The argument applies to any record type equipped with the bounded key function.

The chapter charges two passes over the key range and two over the records. Its linear bound in the input length requires k to be at most a fixed multiple of that length.

# Practice

Keep the five records but reserve 1,000 buckets. What work does the chapter's unit model charge? How much of it depends on the key range?

*Solution.* Initialization and bucket visits cost 2,000 units together. Dispatch and output cost ten more, giving 2,010 units for the five records.
