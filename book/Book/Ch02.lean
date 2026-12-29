import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Count shifts before sorting" =>
%%%
tag := "ch02"
%%%

[Getting Started](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/02%20-%20Getting%20Started)

How much work will insertion sort spend moving records if two of the records have the same key?

Imagine sliding a new record left through an ordered prefix until it reaches the last key less than or equal to its own. Each larger record moves right by one position. Equal keys stay in arrival order. This convention makes insertion stable, a useful guarantee when the records carry information beyond their keys.

An inversion is a pair of positions in the original input whose earlier key strictly exceeds the later one. Each shift during insertion resolves one such pair. The earlier record must move past the new record, and the two will keep their corrected relative order through all later insertions. The input therefore contains enough information to predict the total shift count.

# Follow two records with key three

Label the records `[3a, 1, 3b, 2]`. Inserting 1 shifts 3a once. Inserting 3b leaves 3a where it is. Inserting 2 shifts 3b and then 3a, stopping at 1. The result is `[1, 2, 3a, 3b]` after three shifts. The letters are labels for our eyes and play no role in the comparison.

Count again by the earlier endpoint of each inversion. The record 3a sees two smaller keys to its right, 1 sees none, and 3b sees just 2. Encode the records as 30, 10, 31 and 20. Compare only tens digits. The length of the displaced suffix counts shifts.

```lean
def move (x : Nat) : List Nat → List Nat × Nat
  | [] => ([x], 0)
  | y :: ys =>
    if x / 10 < y / 10 then (x :: y :: ys, ys.length + 1)
    else let (zs, k) := move x ys
         (y :: zs, k)

example : [30,10,31,20].foldl (fun (s : List Nat × Nat) x =>
    let (ys, k) := move x s.1
    (ys, s.2 + k)) ([], 0) = ([10,20,30,31], 3) := by decide
```

# Grow the input at the right edge

[`insertionShiftCount_eq_inversions`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/02%20-%20Getting%20Started/GettingStarted/Inversions.lean#L179)

```
theorem insertionShiftCount_eq_inversions {κ : Type*} [LinearOrder κ]
    (key : α → κ) (xs : List α) :
    insertionShiftCount key xs = inversionCount (xs.map key)
```

The theorem accepts a function from records to keys in any linear order. It equates `insertionShiftCount` on the records with `inversionCount` on their mapped keys. Ordinary induction peels the first element off a list. Here `List.reverseRecOn` peels the last one off, matching the point at which the algorithm receives a new record.

For an appended singleton, split the inversion count into pairs within the prefix, within the singleton and across the boundary. The singleton has no internal pairs. The induction hypothesis handles the prefix. Filtering the old records for keys larger than the new key counts exactly the crossing pairs and yields the extra shifts.

A comparison that stops the scan may move nothing. An already ordered list has zero shifts even though insertion still inspects earlier keys.

# Practice

Append a record with key 1 to the original four records. How many shifts does it add? Where does it finish relative to the old 1?

*Solution.* It passes 2 and both records with key 3, adding three shifts for a total of six. It lands immediately after the earlier 1.
