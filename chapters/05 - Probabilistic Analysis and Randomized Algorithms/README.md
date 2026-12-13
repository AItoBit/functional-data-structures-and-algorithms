# Chapter 5 · Probabilistic Analysis and Randomized Algorithms

This Lean 4 project covers the mathematical content of §§5.1–5.4 of *Introduction to Algorithms*, third edition, pp. 114–145. It includes the five numbered lemmas, all 22 exercises and both end-of-chapter problems. [Prob.lean](Prob.lean) imports the chapter under `CLRS.Prob`.

## Build and run

Use Elan and run these commands from this directory. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib to 4.19.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

[Audit.lean](Audit.lean) traverses the dependencies of every logical declaration in the chapter modules, including private helpers. It fails on any foundation outside `propext`, `Classical.choice` and `Quot.sound`. It also prints dependencies for individual results.

[Examples.lean](Examples.lean) checks reproducible runs with fixed random draws. For example, the interval sampler rejects the three bits 111 before 010 selects 5 from the inclusive interval 3 through 7. The search example distinguishes a completed miss from an exhausted tape with one unchecked position.

To explore the project, place this snippet in a Lean file in the chapter directory.

```lean
import Prob
open CLRS.Prob

#check Hiring.expected_hires
#check Shuffle.invariant
#check Birthday.triple_threshold
#check Streak.exercise_547
#check Search.search_series

#eval Online.exactCutoff 5
#eval Online.exactCutoff 1000
```

The last two commands return 2 and 368, the exact numbers of candidates to skip. The choice for five candidates illustrates why optimizing the finite success probability and rounding the continuous optimum can give different answers.

## Proof map

A random tape stores the independent choices a procedure reads. A uniform finite tape assigns equal weight to all complete choice sequences. For algorithms with potentially unbounded runtime, the proofs compute first-success probabilities or limits of truncated costs and show that unfinished probability tends to zero. Array positions are zero-based. In the formulas below, $i$ denotes a one-based interview number, $\lg$ uses base two and $H_n=\sum_{i=1}^n 1/i$.

| Result | Lean entry points | What is proved |
| --- | --- | --- |
| Lemma 5.1 | [`Indicators.lemma51`](Prob/Indicators.lean) | For every measurable event $A$ in a probability space, $\mathbb E[\mathbf 1_A]=\Pr(A)$. The finite sum rule needs no independence. |
| Lemma 5.2 | [`Hiring.chance`, `expected_hires`](Prob/HiringLaw.lean), [`lemma52`](Prob/HiringCost.lean) | Under a uniform input order, interview $i$ produces a hire with probability $1/i$. The expected number of hires is $H_n$. |
| Lemma 5.3 | [`Hiring.lemma53`](Prob/HiringCost.lean), [`Shuffle.randomHire_cost`](Prob/ShuffleHiring.lean) | For every fixed input ranking, the actual in-place shuffle gives expected hiring cost $c_hH_n=O(c_h\ln n)$. |
| Lemma 5.4 | [`Shuffle.priority_uniform` and `cubic_uniform`](Prob/ShuffleSort.lean) | Sorting uniform priorities conditioned on distinctness gives each permutation mass $1/n!$. |
| Lemma 5.5 | [`Shuffle.invariant` and `fisher_uniform`](Prob/Shuffle.lean) | At depth $k$ each injective prefix has probability $(n-k)!/n!$. A bijection from complete tapes to permutations proves uniformity. |

## 5.1 · The hiring problem

[Hiring](Prob/Hiring.lean) implements the interview loop and proves that a hire occurs exactly at a new record. The three arrays from p. 123 produce 10, 1 and 3 hires. [HiringExtras](Prob/HiringExtras.lean) constructs the rank assignment and proves the best case. [HiringCost](Prob/HiringCost.lean) separates the fixed interview charge from the variable hiring charge. The mean total cost is $c_i n+c_h H_n$ and $\ln(n+1)\le H_n\le 1+\ln n$.

| Exercise | Construction and guarantee |
| --- | --- |
| 5.1-1 | `preference_order` formalizes the ability to identify a best applicant using asymmetric comparisons and a winner on every triple. This excludes preference cycles. `rank_assignment` produces distinct numerical ranks. |
| 5.1-2 | [`Bits.random_law`](Prob/RandomBits.lean) samples a uniform integer in $[a,b]$. With $N=b-a+1$ and $k=\lceil\lg N\rceil$, reject a $k$-bit word if its value is at least $N$. The expected bit count is $k2^k/N$, between $k$ and $2k$ with a strict upper bound for $N>1$. A singleton needs zero bits. |
| 5.1-3 | [`Biased.unbiased_spec`](Prob/Biased.lean) discards equal pairs and returns the first bit of the first unequal pair. For every $0<p<1$, both answers have probability $1/2$ and the expected number of calls is $1/(p(1-p))$. |

[Retry](Prob/Retry.lean) derives the geometric law from products of draw probabilities on the actual finite runner. `terminates` and `cost` use convergent sums. [Costs](Prob/Costs.lean) proves the logarithmic bit bound in asymptotic notation.

## 5.2 · Indicators

[Indicators](Prob/Indicators.lean) computes $1/2$ for a single fair toss and $n/2$ for $n$ tosses. The hiring proofs use insertion of a final rank to count records.

| Exercise | Answer | Declaration |
| --- | --- | --- |
| 5.2-1 | One hire has probability $1/n$. Hiring everyone has probability $1/n!$ for $n\ge1$. | [`probability_one` and `probability_all`](Prob/HiringCost.lean) |
| 5.2-2 | Exactly two hires have probability $H_{n-1}/n$ for $n\ge1$. | [`probability_two`](Prob/HiringCost.lean) |
| 5.2-3 | The sum of $n$ fair six-sided dice has mean $7n/2$. | `die_indicators` and `dice` |
| 5.2-4 | A nonempty uniform hat permutation returns one correct hat on average. | `hat_marginal` and `hats` |
| 5.2-5 | The expected inversion count is $n(n-1)/4$. | `inverted` and `inversions` |

## 5.3 · Randomized algorithms

[Shuffle](Prob/Shuffle.lean) counts exactly $n$ suffix draws and swaps for Fisher–Yates, including the final singleton. [Costs](Prob/Costs.lean) prices the same suffix sizes in fair bits and bounds their summed expected cost between $n\lg n/6$ and $4n\lg n$ for $n\ge9$. The comparison-tree proof `sorting_lower` shows that sorting distinct priorities requires $\Omega(n\lg n)$ comparisons in the worst case. The merge-sort and radix-sort implementations referenced on p. 125 belong to other chapters.

| Exercise | Checked result |
| --- | --- |
| 5.3-1 | `initialized_invariant` proves the variant with an initial swap and a nonempty prefix. `initialized_uniform` gives the final distribution. |
| 5.3-2 | [`kelp_avoids_identity` and `kelp_omits`](Prob/ShuffleVariants.lean) show that the strict-suffix variant avoids the identity for $n\ge2$ but omits some nonidentity permutations for every $n\ge3$. |
| 5.3-3 | [`swapAll_nonuniform`](Prob/ShuffleVariants.lean) rules out uniformity for every $n\ge3$ by a divisibility argument on the number of tapes. |
| 5.3-4 | [`cyclic_marginal` and `cyclic_nonuniform`](Prob/ShuffleVariants.lean) show that each position is marginally uniform while the full permutation fails uniformity for $n\ge3$. |
| 5.3-5 | [`Occupancy.priorities`](Prob/Occupancy.lean) proves that the probability of distinct independent priorities in a range of size $n^3$ is at least $1-1/n$ for $n>0$. |
| 5.3-6 | [`tieSort` and `duplicate_uniform`](Prob/ShuffleSort.lean) use an independent shuffled secondary key. They preserve priority order and yield a uniform permutation even conditional on a collision. |
| 5.3-7 | [`Sample.run_spec`, `ways` and `uniform`](Prob/Sample.lean) prove that each $m$-subset has exactly $m!$ tapes, hence probability $1/\binom{n}{m}$. The algorithm uses exactly $m$ calls, including the case $m=0$. |

## 5.4 · Applications

### Birthdays and collisions

[Birthday](Prob/Birthday.lean) counts injective words, proves the recurrence for distinct birthdays and bounds the distinct probability by $\exp(-k(k-1)/(2n))$ for $k$ people and $n$ dates. [BirthdayPairs](Prob/BirthdayPairs.lean) derives the expected number of equal-date pairs, $k(k-1)/(2n)$. These quantities give different thresholds. All numerical thresholds below are certified by exact inequalities and monotonicity.

| Days | First group with collision probability at least 1/2 | First group with expected pair count at least 1 |
| ---: | ---: | ---: |
| 365 | 23 | 28 |
| 669 | 31 | 38 |

[BirthdayScale](Prob/BirthdayScale.lean) proves that both group sizes and the expected waiting time to the first collision grow as $\Theta(\sqrt n)$.

| Exercise | Result |
| --- | --- |
| 5.4-1 | [`my_birthday` and `july_fourth`](Prob/BirthdayTargets.lean) give 253 other people for a match to your birthday with probability at least half, or 254 people including you. For at least two people on July 4, the probability first exceeds half at 613 people. |
| 5.4-2 | [`firstHit_total` and `expectation_eq`](Prob/BirthdayWaiting.lean) include the toss that first repeats a bin. The mean is $\sum_{j=0}^{b} b^{\underline{j}}/b^j$, where the numerator is a falling factorial. |
| 5.4-3 | [`pairwise_independent` and `collision_contrast`](Prob/BirthdayWitness.lean) take two uniform independent residues $X,Y$ modulo three and form $(X,Y,-X-Y)$. All pairs are independent. The collision probability is $1/3$, compared with $7/9$ under joint independence. |
| 5.4-4 | [`triple_threshold`](Prob/BirthdayTriple.lean) interprets “likely” as probability at least half. With 365 days the first group size is **88**. The kernel checks the recurrence at both 87 and 88. |
| 5.4-5 | [`distinct_eq`](Prob/Birthday.lean) gives $n^{\underline{k}}/n^k$ for a uniform length-$k$ word over $n>0$ symbols, including probability zero for $k>n$. This is the no-collision event. |

### Balls and bins

[Bins](Prob/Bins.lean) and [Occupancy](Prob/Occupancy.lean) derive the binomial distribution for a fixed bin and its mean $n/b$ from independent uniform tosses. [Search](Prob/Search.lean) proves the geometric waiting law, mean $b$ for a specified bin and mean $bH_b$ for collecting all bins. [SearchTail](Prob/SearchTail.lean) identifies the finite models and proves convergence of the survival-probability series.

**Exercise 5.4-6.** With $n>0$ balls and $n$ bins, `empty_and_singleton` gives expected counts $n(1-1/n)^n$ for empty bins and $n(1-1/n)^{n-1}$ for singleton bins. The theorem includes $n=1$.

### Streaks

[Streak](Prob/Streak.lean) counts overlapping all-head windows. [StreakUniform](Prob/StreakUniform.lean) identifies its recursive fair-coin average with the uniform finite model. For $1\le k\le n$, the mean number of length-$k$ windows is $(n-k+1)/2^k$. [StreakAvoid](Prob/StreakAvoid.lean) proves a recurrence for the probability of avoiding a run, an exponential upper bound and the disjoint-block estimate.

[StreakBounds](Prob/StreakBounds.lean) proves the upper tail bound, including the 1,000-flip examples. [StreakExpectation](Prob/StreakExpectation.lean) proves the complementary lower bound and $\mathbb E[L_n]=\Theta(\lg n)$ for the longest streak $L_n$. For fixed $c>0$, the expected number of windows of length $\lfloor c\lg n\rfloor$ is $\Theta(n^{1-c})$.

**Exercise 5.4-7.** `exercise_547` establishes the strict inequality

$$
\Pr(L_n\le \lg n-2\lg\lg n)<1/n
$$

for every $n\ge3$. At $n=2$ the threshold is one and three of the four flip sequences have longest run at most one. `two_counterexample` proves this exception exactly.

### Online hiring

[Online](Prob/Online.lean) rejects the first $k$ candidates, takes the first later record and falls back to the last candidate. [OnlineBridge](Prob/OnlineBridge.lean) verifies a scan, proves that its choice depends only on the prefix observed so far, and links it to Fisher–Yates on arbitrary input ranks. For $0<k<n$, [OnlineLaw](Prob/OnlineLaw.lean) proves

$$
\Pr(\text{hire the best})=\frac{k}{n}\sum_{j=k}^{n-1}\frac1j.
$$

[OnlineBounds](Prob/OnlineBounds.lean) proves the logarithmic estimates, with $k>1$ for the upper estimate involving $\ln(k-1)$. The continuous lower bound peaks at $n/e$. Skipping $\lfloor n/e\rfloor$ applicants for $n\ge3$ guarantees success probability at least $1/e$ and comes within $1/n$ of the optimal probability. For $n=2$, skipping one gives probability $1/2$. Both the rounded strategy and the optimum converge to $1/e$ in success probability.

[OnlineOptimum](Prob/OnlineOptimum.lean) computes the exact maximizing cutoff with a rational backward scan. `exact_probability` proves optimality among every allowed integer cutoff for the given number of candidates.

## Problem 5-1 · Probabilistic counting

[Counter](Prob/Counter.lean) specifies a scale $r(0)=0$ with gaps at least one, ensuring that the reciprocal gap is a valid transition probability. Integer scales automatically meet this gap condition when strictly increasing. The ordinary and exponential scales work. The original Fibonacci example repeats $F_1=F_2$, so `fibonacci_gap` records the failure and `valid_fibonacci` verifies the shifted scale $F_{i+2}-1$.

- **(a)** `drift` proves that one step adds one unit in expectation, and `unbiased` gives mean $n$ after $n$ operations in the unlimited model.
- **(b)** `variance_linear` gives variance $(d-1)n$ for spacing $d\ge1$. In particular, `variance_100` gives exactly $99n$.

[CounterFinite](Prob/CounterFinite.lean) models a $b$-bit register that signals overflow and retains its last value. Both formulas hold before overflow is possible. If $p$ is the probability of overflow during the run, `finite_bias` proves $p\le n-\mathbb E[\text{display}]\le np$. Under this convention exact unbiasedness holds precisely for zero overflow risk. `one_bit` gives an explicit example with arbitrarily small positive risk.

## Problem 5-2 · Searching an unsorted array

[Search](Prob/Search.lean) implements random search with replacement and tracks the remaining unseen indices. [SearchTail](Prob/SearchTail.lean) shows that the probability of unfinished search tends to zero and sums the survival probabilities. [SearchOrder](Prob/SearchOrder.lean) verifies the deterministic scan and the scan after an in-place shuffle. Positions are treated as distinct even when their values agree.

Let $n>0$ be the array length and $k$ the number of matches. A probe costs one unit and shuffling costs $n$ additional draw-and-swap steps. Average scan costs use uniformly permuted inputs. The randomized algorithms average over their own choices.

| Parts | Strategy | Matches | Mean cost | Worst cost |
| --- | --- | --- | --- | --- |
| a–d | With replacement | $k=0$ | $nH_n$ | Unbounded for $n\ge2$ |
| b–c | With replacement | $k>0$ | $n/k$ | Unbounded if $k<n$, otherwise 1 |
| e–f | Deterministic scan | $k>0$ | $(n+1)/(k+1)$ | $n-k+1$ |
| g | Deterministic scan | $k=0$ | $n$ | $n$ |
| h | Shuffle then scan | $k>0$ | $n+(n+1)/(k+1)$ | $2n-k+1$ |
| h | Shuffle then scan | $k=0$ | $2n$ | $2n$ |

For $n=1$ a single probe settles the search. The one-match specializations are proved separately as `random_one`, `ordered_one` and `scramble_one`. The worst-case statements for ordered scans include a witness attaining the upper bound. With replacement, `arbitrary_delay` exhibits arbitrarily long sequences of repeated misses when they are possible.

**Part (i).** Under the stated uniform-input cost model, choose the deterministic scan. `choose_scan` proves its mean is at most that of sampling with replacement and strictly lower than that of shuffling first. It also guarantees completion within $n$ probes.
