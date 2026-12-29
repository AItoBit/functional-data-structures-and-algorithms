import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Keep the overlap after a match" =>
%%%
tag := "ch32"
%%%

[String Matching](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/32%20-%20String%20Matching)

The pattern `aba` occurs twice in `ababa`. Why would restarting with an empty match after the first success lose the second occurrence?

A streaming search sees one symbol at a time. Before taking another symbol, the Knuth-Morris-Pratt algorithm keeps a number `q`. It is the length of the longest proper prefix of the pattern that also ends the text already read. A proper prefix is shorter than the whole pattern and may be empty.

For a nonempty pattern, advancing one symbol briefly allows a full-length prefix. When that happens the scan reports the end position of the match. It then follows a failure link to restore the proper-prefix condition. The link points to the longest shorter prefix that is also a suffix of the matched pattern. Such a prefix is called a border.

# One letter does double duty

Read `a`, then `b`. The retained lengths are 1 and 2. The next `a` raises the length to 3, so the scan records the exclusive end position 3. The proper prefixes of `aba` are the empty word, `a` and `ab`. Only the empty word and `a` are suffixes. The longest has length 1.

Retain that last `a`. The next `b` extends it to `ab`, and the final `a` completes the second occurrence at end position 5. Subtracting the pattern length gives starting shifts 0 and 2. The example encodes the letters as 0 and 1 and checks both slices of the same text.

```lean
example : [0, 1, 0, 1, 0].take 3 = [0, 1, 0] ∧
    ([0, 1, 0, 1, 0].drop 2).take 3 = [0, 1, 0] := by decide
```

# What survives the reset

[`reset_best`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/32%20-%20String%20Matching/StringMatching/KMPMatch.lean#L10)

```
theorem reset_best (p t : List α) (f : ℕ → ℕ) (r : ℕ) (nonempty : 0 < p.length)
    (ok : TableOK p f p.length) (best : Best p t p.length r) :
    Best p t (p.length-1) (reset p.length f r)
```

Assume decidable equality on symbols, a nonempty pattern and a correct failure table. The proposition `Best` combines a bound on the retained length, a suffix witness and a greatest-length property. If the advance fell short of the pattern length, its result already satisfies the tighter bound. The same suffix and maximality facts remain valid.

After a full match, the table supplies the greatest border of the pattern. This border is a suffix of the text by transitivity. To show maximality, take any other proper prefix ending the text. It is shorter than the full matching suffix, so it must end that suffix as well. The table's greatest-border property now bounds its length.

The empty pattern has no proper prefix. The search handles it separately by returning every boundary, including the final one.

# Practice

For pattern `aaa` and text `aaaaa`, what length survives each match and what shifts are reported?

*Solution.* The longest proper border is `aa`, so the retained length is 2. The end positions are 3, 4 and 5, giving shifts 0, 1 and 2.
