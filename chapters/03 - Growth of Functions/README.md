# 3. Growth of Functions

Lean 4 formalization of Chapter 3, pp. 43–64, of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein. It covers the mathematical content of §§3.1–3.2, Theorem 3.1, equations (3.1)–(3.25), 16 exercises, and six problems. The chapter notes are historical context.

## Build and check

Run these commands from this directory with Elan installed. The project pins Lean and Mathlib to v4.19.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the transitive dependencies of the logical declarations in every chapter module, including private lemmas. It fails on dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the dependencies of selected results individually.

To explore the development in Lean, import [Growth.lean](Growth.lean).

```lean
import Growth
open CLRS.Growth

#check bigTheta_iff
#check polynomial_bounds
#check robbins_formula
#check Ranking.ordering
#check divideByLg_theta
```

## From the text to Lean

The input size is normally a natural number and the cost is real. `∀ᶠ n in atTop` means that a statement holds for every size beyond some threshold. A threshold can always be increased to at least one. [Bounds](Growth/Bounds.lean) keeps the chapter's nonnegativity conditions and strict inequalities. [Notation](Growth/Notation.lean) proves when the corresponding Mathlib norm comparisons are equivalent. In particular, translating little-o requires eventual positivity of the reference function. For a ratio tending to infinity the denominator must also be positive on a tail.

| Source | Where to start | Result |
| --- | --- | --- |
| §3.1, Theorem 3.1, (3.1) | [Bounds](Growth/Bounds.lean), [Notation](Growth/Notation.lean) | Five predicates, transitivity, symmetry, duality, limits, polynomial examples, anonymous terms, uniform costs, and the merge-versus-insertion comparison |
| (3.2)–(3.9) | [Notation](Growth/Notation.lean), [Elementary](Growth/Elementary.lean) | Real shifts, monotonicity, floor and ceiling laws, integer remainders and divisibility |
| (3.10)–(3.17) | [Rates](Growth/Rates.lean), [Elementary](Growth/Elementary.lean), [Consequences](Growth/Consequences.lean) | Powers, exponential and logarithmic series, the quadratic remainder near zero, base changes, and polylogarithmic growth |
| (3.18)–(3.21) | [Stirling](Growth/Stirling.lean), [Factorial](Growth/Factorial.lean) | The strict Robbins correction for every positive integer, explicit relative error estimates, and factorial comparisons |
| Iteration and (3.22)–(3.25) | [Iteration](Growth/Iteration.lean), [Fibonacci](Growth/Fibonacci.lean) | First hitting times, iterated logs, both golden roots, Binet's formula, nearest-integer rounding, and exponential growth |

The degree-zero case in `constant_theta_one` makes the sign convention explicit. A constant has order Θ(1) exactly when it is positive. For Fibonacci index zero the absolute value of the conjugate's zeroth power equals one. The scaled rounding error is still strictly less than one half, as `fibonacci_error` proves at every index.

## Exercise index

| §3.1 | Main declarations | §3.2 | Main declarations |
| --- | --- | --- | --- |
| 3.1-1 | `max_theta_sum` | 3.2-1 | `monotone_operations`, `monotone_composition` |
| 3.1-2 | `shifted_power_theta` | 3.2-2 | `log_power_swap` |
| 3.1-3 | `at_least_bigO_vacuous`, `at_least_bigO_universal_fails` | 3.2-3 | `lg_factorial_theta`, `two_pow_little_factorial`, `factorial_little_self_pow` |
| 3.1-4 | `pow_succ_bigO`, `pow_double_not_bigO` | 3.2-4 | `logarithmic_factorials`, `ceil_lg_lg_factorial_linear` |
| 3.1-5 | `bigTheta_iff` | 3.2-5 | `exercise_3_2_5` |
| 3.1-6 | `uniformTheta_iff`, `extrema_bounds` | 3.2-6 | `golden_roots`, `golden_roots_complete` |
| 3.1-7 | `little_disjoint` | 3.2-7 | `fibonacci_closed_form` |
| 3.1-8 | `BigO₂`, `BigOmega₂`, `BigTheta₂`, `bigTheta₂_iff` | 3.2-8 | `Variations.invert_mul_log` |

Exercise 3.1-6 assumes that best and worst costs are attained at each size. The constants for the uniform bound apply to every input of that size. Exercise 3.1-8 uses the printed **or** between the two threshold tests, so either coordinate suffices.

## Problems

### 3-1. Polynomials

[Rates](Growth/Rates.lean) proves that the sign of the leading coefficient determines eventual positivity. Lower-degree terms form a finite sum of little-o terms. [Consequences](Growth/Consequences.lean) gives all five conclusions in `polynomial_bounds` for arbitrary real exponents and a positive leading coefficient.

### 3-2. Relative growth

[Comparisons](Growth/Comparisons.lean) proves every cell as a logical equivalence. Here $\epsilon>0$ and $c>1$. The first two proofs work for every real $k$. In row (c), [Oscillation](Growth/Oscillation.lean) constructs arbitrarily large **integer** inputs near sine peaks and troughs.

| Row | A | B | O | o | Ω | ω | Θ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| a | $(\lg n)^k$ | $n^\epsilon$ | Yes | Yes | No | No | No |
| b | $n^k$ | $c^n$ | Yes | Yes | No | No | No |
| c | $\sqrt n$ | $n^{\sin n}$ | No | No | No | No | No |
| d | $2^n$ | $2^{n/2}$ | No | No | Yes | Yes | No |
| e | $n^{\lg c}$ | $c^{\lg n}$ | Yes | No | Yes | No | Yes |
| f | $\lg(n!)$ | $\lg(n^n)$ | Yes | No | Yes | No | Yes |

### 3-3. Ordering 30 functions

[Ranking.entries](Growth/Ranking.lean) lists the functions from fastest to slowest in **24 classes**. `Ranking.ordering` proves Ω for every earlier/later pair, Θ exactly for equal class numbers, and ω exactly for different classes in that order. This covers all 435 pairs. The comparisons use [Slow](Growth/Slow.lean), [Fast](Growth/Fast.lean), [Iteration](Growth/Iteration.lean), and [Factorial](Growth/Factorial.lean).

The printed factorial of a logarithm needs an integer argument. Following Exercise 3.2-4, the ranking uses $\lceil\lg n\rceil!$. All logarithmic comparisons concern a tail where the arguments are positive.

For part (b), [Spike](Growth/Spike.lean) constructs one nonnegative function for the entire collection. It vanishes on even inputs. On odd inputs it multiplies the sum of all absolute values by the input size. `Ranking.simultaneous_witness` applies this construction to the 30 entries.

### 3-4 and 3-5. Properties and alternative bounds

[Variations](Growth/Variations.lean) proves 3-4(c,f,h) and refutes (a,b,d,e,g). The last counterexample to invariance under halving works with both real and integer division.

For 3-5, an infinitely-often lower bound detects recurring expensive sizes but gives no guarantee for every sufficiently large size. `alternating_cost_separation` exhibits the difference. Both directions of Theorem 3.1 survive the absolute-value upper bound. For soft bounds, `softTheta_iff` combines the two logarithmic exponents by taking their maximum.

### 3-6. Iterated functions

[Iteration](Growth/Iteration.lean) uses `FirstHit` to specify the first index at or below the threshold. A natural ceiling truncates negative answers to zero. The table gives the results for $x>1$.

| Row | Update | Threshold | First hit or growth |
| --- | --- | --- | --- |
| a | $x-1$ | 0 | $\lceil x\rceil$ |
| b | $\lg x$ | 1 | $\lg^*x$ |
| c | $x/2$ | 1 | $\lceil\lg x\rceil$ |
| d | $x/2$ | 2 | $\lceil\lg(x/2)\rceil$ |
| e | $\sqrt{x}$ | 2 | $\lceil\lg(\lg x)\rceil$ truncated at zero |
| f | $\sqrt{x}$ | 1 | Never reached |
| g | $x^{1/3}$ | 2 | $\lceil\log_3(\lg x)\rceil$ truncated at zero |
| h | $x/\lg x$ | 2 | $\Theta(\lg x/\lg\lg x)$ |

For (h), `divideByLg_bounds` gives explicit two-sided estimates once the binary logarithm is at least four. `divideByLg_theta` states the asymptotic result for natural input sizes.
