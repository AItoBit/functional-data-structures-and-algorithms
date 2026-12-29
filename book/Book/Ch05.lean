import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "How often does a record fall?" =>
%%%
tag := "ch05"
%%%

[Probabilistic Analysis and Randomized Algorithms](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/05%20-%20Probabilistic%20Analysis%20and%20Randomized%20Algorithms)

A hiring committee replaces its choice whenever a better candidate arrives. Can the average number of hires be fractional?

Give each candidate a distinct rank, with larger ranks preferred. A candidate sets a record when every earlier rank is smaller. The committee always hires the first arrival and then hires precisely those who set new records. With a fixed arrival order the count is completely determined. Randomness enters through the choice of order.

Assume every permutation of the ranks is equally likely. At position i, counting from one, the best among the first i arrivals is equally likely to occupy any of those positions. The probability of a record there is therefore one divided by i. Represent a hire by 1 and a pass by 0. Adding the averages of these indicators gives the average number of hires.

# Six orders for three candidates

Use ranks 1, 2 and 3. In order `123` every arrival improves on the previous best, for three hires. Orders `132`, `213` and `231` each produce two. In `312` and `321` the best arrives first, so the committee makes just one hire. The six counts sum to eleven.

Now group by position. All six orders contribute a hire at the first position, three at the second and two at the last. Dividing by six gives one plus one half plus one third. The mean of eleven sixths describes the whole experiment even though a single run always produces an integer. The check keeps a common denominator of six.

```lean
example : ([3, 2, 2, 2, 1, 1] : List Nat).sum =
    6 + 3 + 2 := by decide
```

# Read the same sum in two directions

[`expected_hires`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/05%20-%20Probabilistic%20Analysis%20and%20Randomized%20Algorithms/Prob/HiringLaw.lean#L133)

```
theorem expected_hires (n : ℕ) :
    average (fun σ : Ranks n => (hires σ:ℝ)) = H n
```

The chapter represents arrival orders by permutations of a finite rank type. Its average sums over those permutations and divides by their count. The lemma `chance` gives the mean of the indicator at each position. Lean numbers positions from zero, so the denominator in that lemma is the index plus one.

The proof first expresses the real-valued hire count as the sum of the indicators for a fixed order. It then exchanges the finite sum over positions with the finite sum over orders. The result is the harmonic sum `H n`. No assumption of independence between different hire decisions is needed for this exchange.

The uniform distribution is doing real work. A scheduling rule that always interviews the strongest candidate first gives exactly one hire for every nonempty pool.

# Practice

For four uniformly ordered candidates, how many of the 24 orders yield a hire in the last position? What is the new expected total?

*Solution.* The strongest must arrive last. The other three have six possible orders. The expected total rises by six twenty-fourths, from eleven sixths to twenty-five twelfths.
