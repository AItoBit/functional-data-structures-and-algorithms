import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What crosses the midpoint?" =>
%%%
tag := "ch04"
%%%

[Divide-and-Conquer](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/04%20-%20Divide-and-Conquer)

The best run of gains can start in one recursive call and finish in another. What information must survive the split?

Given a sequence of signed changes, find a nonempty contiguous segment with the largest sum. Use half-open endpoints so that the segment from i to j contains the change at i and stops just before j. Subtracting the prefix sum at i from the prefix sum at j gives its weight. Adjacent segments then add without double counting.

Split the range at an interior index m. Every admissible segment lies wholly on the left, wholly on the right or strictly across m. The two recursive answers settle the first two classes. For the third, any suffix ending at m can meet any prefix beginning there. That freedom lets us maximize the two contributions separately.

# A loss worth keeping

Split the changes `[-5, 4, -1, 3, -6, 2]` just before 3. The best segment confined to the left is `[4]`, worth 4. On the right `[3]` wins with 3. Concatenating those two local winners would skip the loss between them and violate contiguity.

The left suffixes, starting with the shortest, have sums of minus one, three and minus two. The right prefixes have sums of three, minus three and minus one. Combining the two maxima yields `[4, -1, 3]` with weight 6. The small loss buys access to both gains. The Lean calculation uses signed integers so that every partial sum has its intended value.

```lean
example :
    max (-1 : Int) (max 3 (-2)) + max 3 (max (-3) (-1)) =
    6 := by decide
```

# Combine three certificates

[`solve_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/04%20-%20Divide-and-Conquer/Divide/Subarray.lean#L234)

```
theorem solve_correct (cutoff : ℕ) (A : ℕ → R) (hl : l < h) :
    Optimal A l h (solve cutoff A l h)
```

The theorem assumes a nonempty range and permits any natural cutoff for switching to exhaustive search. Its conclusion includes legal endpoints, agreement of the stored score with their weight and a comparison against every legal alternative. The proof uses strong induction on the range length, allowing the starting and ending indices to change.

A single entry settles the smallest range. Below the cutoff an existing exhaustive-search proof applies. Otherwise the midpoint lies strictly inside, so both recursive calls have smaller ranges. The crossing lemma adds the two boundary optima. The classification of intervals then lets the proof combine the three guarantees into one covering all feasible segments.

The strict inequality between endpoints matters. On an all-negative input an empty segment would score zero and beat every answer allowed by this theorem.

# Practice

Replace the central loss of 1 with a loss of 5. What is the best crossing sum, and which segment now wins overall?

*Solution.* The best left suffix is `[4, -5]`, worth minus one. The right prefix still contributes 3. The crossing score falls to 2, so `[4]` wins with 4.
