# Chapter 4 · Divide-and-Conquer

Lean 4 formalization of the algorithms, recurrence bounds, 38 numbered exercises and six end-of-chapter problems in *Introduction to Algorithms*, third edition, pp. 65–113. The [entry point](Divide.lean) imports all chapter modules. The code lives under `CLRS.Divide`.

## Build and check

Run these commands from this directory with Elan installed. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib to 4.19.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Benchmark.lean
```

[Audit.lean](Audit.lean) checks transitive dependencies of all logical declarations in the chapter modules, including private helpers. It fails on any foundation outside `propext`, `Classical.choice` and `Quot.sound`. The last command runs the separate timing experiment.

For a first check, put the following in a Lean file in this directory.

```lean
import Divide

open CLRS.Divide

#check Subarray.solve_correct
#check Strassen.multiply_correct
#check Master.theorem41
#check Akra.System.akraBazzi
#check Monge.work_bigO

#eval (Subarray.solve 0 (Subarray.changes Subarray.prices) 0 16).value
```

The stock example evaluates to 43. The theorem `Subarray.stock_example` checks the full answer for three algorithms, buying on day 7 and selling on day 11.

## The recurrence theorems

[Introduction](Divide/Introduction.lean) covers the opening linear search, the one-sided upper and lower inequalities, and the two-thirds split. [Trees](Divide/Trees.lean) handles the exact merge-sort recurrence with both floor and ceiling in the same step. It also gives bounds for unequal children whose sizes add up to the parent size.

For $T(n)=aT(q(n))+f(n)$, let $p=\log_b a$. [Master](Divide/Master.lean) assumes $a\ge 1$, $b>1$, eventually positive costs and eventually nonnegative tolls. The recurrence need only hold above a cutoff. The rounding error $q(n)-n/b$ can be any bounded function on a tail. This covers floors, ceilings, mixtures and fixed shifts. No monotonicity of $T$ or $f$ is required.

| Result | Lean declarations | Conclusion |
| --- | --- | --- |
| Theorem 4.1 | [`Master.theorem41`](Divide/Theorem.lean) and [`Rec.small`, `Rec.equal`, `Rec.large`](Divide/Cases.lean) | For a polynomially smaller toll, $T=\Theta(n^p)$. For a matching toll, $T=\Theta(n^p\lg n)$. For a polynomially larger regular toll, $T=\Theta(f)$. |
| Concrete recurrences | [`Rec.of_base` and `model_rec`](Divide/Theorem.lean) | Positive initial costs imply positive running times. A well-founded model exists for every admissible split and toll. |
| Polynomial examples | [PowerCases](Divide/PowerCases.lean) and [Applications](Divide/Applications.lean) | Compare $b^r$ with $a$ for tolls of order $n^r$. Examples include binary search and seven- and eight-product matrix multiplication. |
| Lemmas 4.2–4.4 | [Exact](Divide/Exact.lean) | `lemma42` unrolls the recurrence at $n=b^d$. `sumSmall`, `sumEqual` and `sumRegular` bound internal levels. `masterSmall`, `masterEqual` and `masterLarge` add the leaves. |
| Integer sizes | [Rounding](Divide/Rounding.lean) | Iterated division, depth, cutoff and leaf estimates. `bounded_error` bounds the accumulated error by $b/(b-1)$ for per-step error at most one. |

For case 3 the regularity inequality is $a f(q(n))\le c f(n)$ eventually for some $c<1$. The distinction between regularity and positivity matters for the auxiliary statements below.

## Exercise index

The theorem names in the tables are local to the linked modules. Here $\lg$ means base-two logarithm. Changing a fixed logarithm base inside an asymptotic factor changes only a constant.

### 4.1 · Maximum subarrays

[Subarray](Divide/Subarray.lean) uses zero-based half-open intervals $[l,h)$. A result contains both endpoints and the sum. `classify` and `crossing_correct` justify the three cases at a split. `optimal_trade` connects price changes to profits. Different optimal intervals can have equal sums, so `implementations_agree` compares values. [SubarrayCost](Divide/SubarrayCost.lean) counts input reads.

| Exercise | Checked result |
| --- | --- |
| 4.1-1 | `all_negative` and `first_largest` identify the first largest singleton on a strictly negative input. |
| 4.1-2 | `brute_correct` and `brute_pairs` give an optimal interval and exactly $n(n+1)/2$ reads. |
| 4.1-3 | `solve_correct` works for every hybrid cutoff. `divide_exact` gives $(k+1)2^k$ reads at $n=2^k$ and `divide_nlogn` gives $\Theta(n\lg n)$ on arbitrary sizes. |
| 4.1-4 | `withEmpty_correct` permits an empty interval of value zero. |
| 4.1-5 | `extend_correct`, `forward_correct` and `linear_correct` prove the forward scan. `linear_reads` gives exactly $n$ reads. |

[Benchmark.lean](Benchmark.lean) times 12 deterministic integer arrays per batch. It alternates the order of the two algorithms, takes the median of seven batches and checks both answers against the linear scan. The crossover is the first of three consecutive lengths at which recursion wins. The hybrid switches to brute force strictly below the measured cutoff, so testing it begins at that cutoff.

| Local Lean interpreter run | Original crossover | Hybrid crossover |
| --- | ---: | ---: |
| 1 | 11 | 11 |
| 2 | 10 | 10 |
| 3 | 10 | 10 |
| Clean rebuild | 11 | 11 |

The hybrid left the measured crossover unchanged in these runs. This is machine-dependent timing data. The operation counts above are proved for all valid inputs.

### 4.2 · Matrix multiplication

[Strassen](Divide/Strassen.lean) proves the ordinary product, the seven-product identity, recursive multiplication and padding over rings where multiplication need not commute. [MatrixRates](Divide/MatrixRates.lean) proves the work bounds and compares exponents using exact integer inequalities. The cost model materializes each intermediate block once and counts scalar arithmetic.

| Exercise | Checked result |
| --- | --- |
| 4.2-1 | `sample_trace` checks the ten sums, seven products and output rows $(18,14)$ and $(62,66)$. |
| 4.2-2 | `seven_eq_eight`, `oneLevel_correct` and `recursive_correct` verify the block algorithm. |
| 4.2-3 | `multiply_correct` and `strassen_theta` give correctness after padding and cropping, with work $\Theta(n^{\lg 7})$. |
| 4.2-4 | `ternary_faster_iff` and `ternary_optimal_time` give the largest eligible count 21 and $\Theta(n^{\log_3 21})$ for a scheme with that count. |
| 4.2-5 | `pan_times` ranks the 70, 68 and 72 schemes in that order, all asymptotically faster than Strassen under the given product counts. |
| 4.2-6 | `tallWide_correct`, `wideTall_correct` and `rectangular_theta` give $\Theta(k^2 n^{\lg 7})$ and $\Theta(k n^{\lg 7})$ respectively. |
| 4.2-7 | `complexThree_correct` computes both components with three real products. |

### 4.3 · Substitution

| Exercises | Modules and results |
| --- | --- |
| 4.3-1, 4.3-2 | [Substitution](Divide/Substitution.lean) proves quadratic and logarithmic upper bounds in `previous_linear` and `ceiling_logarithmic`. |
| 4.3-3, 4.3-4 | `floor_theta` proves $\Theta(n\lg n)$. `floor_base` handles the boundary at one by strengthening the induction hypothesis. |
| 4.3-5 | [`merge_theta`](Divide/Trees.lean) proves $\Theta(n\lg n)$ for the exact odd/even split and an arbitrary eventually linear toll. |
| 4.3-6 | `shifted_half` translates by 34 to remove the offset of 17. |
| 4.3-7, 4.3-8 | [SubstitutionPowers](Divide/SubstitutionPowers.lean) checks why the leading term alone fails. Subtracting $3x$ or $x$ closes the respective induction, yielding $\Theta(x^{\log_3 4})$ and $\Theta(x^2)$. |
| 4.3-9 | `sqrt_three` gives $\Theta((\lg x)^{\lg 3})$. The worked two-branch example `sqrt_two` gives $\Theta(\lg x\lg\lg x)$. Both use real inputs and bounded base intervals. |

### 4.4 · Recursion trees

[TreesExamples](Divide/TreesExamples.lean) checks level costs, geometric sums and the substitution steps. [Applications](Divide/Applications.lean) supplies the corresponding all-size results. [Introduction](Divide/Introduction.lean) proves the upper bound in Figure 4.6 for both exact real thirds and the two independently rounded-down children. [Trees](Divide/Trees.lean) gives matching lower bounds for positive linear work and exact proportional splits.

| Exercises | Results |
| --- | --- |
| 4.4-1, 4.4-2, 4.4-3 | `tree1`, `tree2` and `tree3` give orders $n^{\lg 3}$, $n^2$ and $n^2$. |
| 4.4-4 | `decrement_double` gives $T(n+1)+1=2^n(T(1)+1)$. |
| 4.4-5 | `mixed_upper` proves $T(n)\le(1+\lvert T(1)\rvert)n^{(\lg n)/2+7}$ for $n\ge2$ by bounding the decrement chain and its side trees. |
| 4.4-6, 4.4-9 | `thirds` and `proportional_split` give $\Theta(n\lg n)$ for positive linear work. |
| 4.4-7 | `binary_level`, `four_half_step` and `tree7` yield $\Theta(n^2)$. |
| 4.4-8 | `decrement_fixed` gives $\Theta(n^2)$ for every fixed positive integer decrement. |

For 4.4-7 each node creates four children. The diagram expands the first child one level further. The other three expand identically until the base case.

```mermaid
flowchart TD
    A["T(n)"] --> B["T(⌊n/2⌋)"]
    A --> C["T(⌊n/2⌋)"]
    A --> D["T(⌊n/2⌋)"]
    A --> E["T(⌊n/2⌋)"]
    B --> F["T(⌊n/4⌋)"]
    B --> G["T(⌊n/4⌋)"]
    B --> H["T(⌊n/4⌋)"]
    B --> I["T(⌊n/4⌋)"]
```

At internal level $i$ there are $4^i$ nodes of size $\lfloor n/2^i\rfloor$. For a power of two, the total level toll is $cn2^i$. Both the sum of those tolls for positive $c$ and the leaf count grow quadratically.

### 4.5–4.6 · Master method and its proof

| Exercise | Checked result |
| --- | --- |
| 4.5-1 | [`quarters_a` through `quarters_d`](Divide/Applications.lean) give orders $\sqrt n$, $\sqrt n\lg n$, $n$ and $n^2$. |
| 4.5-2 | [`caesar_faster_iff`](Divide/MatrixRates.lean) and [`caesar_rounded`](Divide/Theorem.lean) prove the exact threshold of 48 subproblems for padded and rounded recurrences. |
| 4.5-3 | [`binarySearch`](Divide/Applications.lean) gives $\Theta(\lg n)$. |
| 4.5-4 | [`logarithmic_gap` and `gap_quadratic`](Divide/ExactGap.lean) exclude all three standard cases and prove $\Theta(n^2\lg^2 n)$. |
| 4.5-5 | `regularity_counterexample` gives a positive toll satisfying the polynomial lower bound while violating regularity. |
| 4.6-1 | [`iterated_ceil`](Divide/Exact.lean) proves $n_j=\lceil n/b^j\rceil$ for positive integer $b$. |
| 4.6-2 | `masterLogBase` increases the logarithm exponent from $k$ to $k+1$ for every real $k\ge0$ on exact powers of $b$. |
| 4.6-3 | [`regular_gap`](Divide/Cases.lean) proves a polynomial gap from regularity and eventual positivity. [`zero_toll_regular`](Divide/ExactGap.lean) explains why the sign hypothesis matters. |

**A qualification for Lemma 4.3(3).** With branching factor one, let the toll equal one at height one and zero elsewhere. Eventual regularity holds, yet each larger tree retains cost one while its root toll is zero. [`regular_zero_tail` and `sumRegular_iff`](Divide/Exact.lean) give the counterexample and precise criterion. Under nonnegativity and eventual regularity, the internal sum is of the same order as the toll exactly when the toll is eventually positive or vanishes at every positive height. The polynomial lower bound in Theorem 4.1 case 3 already supplies eventual positivity.

## End-of-chapter problems

### 4-1 and 4-3 · Recurrence solutions

[Applications](Divide/Applications.lean) handles 4-1(a–f) and 4-3(a,c). [Examples](Divide/Examples.lean) handles 4-1(g) and 4-3(b,d–j). Every entry in the table gives a tight order of growth.

| Part | 4-1 | 4-3 |
| --- | --- | --- |
| a | $n^4$ | $n^{\log_3 4}$ |
| b | $n$ | $n\lg\lg n$ |
| c | $n^2\lg n$ | $n^{5/2}$ |
| d | $n^2$ | $n\lg n$ |
| e | $n^{\lg 7}$ | $n\lg\lg n$ |
| f | $\sqrt{n}\lg n$ | $n$ |
| g | $n^3$ | $\lg n$ |
| h | — | $n\lg n$ |
| i | — | $n/\lg n$ |
| j | — | $n\lg\lg n$ |

The discrete examples use integer division for shrinking arguments. `harmonicLevels` covers both divisors in 4-3(b,e) with one proof for any integer divisor at least two. The iterated square root in 4-3(j) uses real inputs and a constant base cost on $[2,4]$.

### 4-2 · Parameter passing

[Passing](Divide/Passing.lean) keeps the original size $N$ fixed across calls of size $n$. The model charges the initial call and excludes a terminal empty search. `search_recurrences`, `merge_recurrences`, `search_solutions` and `merge_solutions` cover all six cases. At the top level, $n=N$.

| Algorithm | Pointer | Entire array | Active range |
| --- | --- | --- | --- |
| Binary search | $\Theta(\lg N)$ | $\Theta(N\lg N)$ | $\Theta(N)$ |
| Merge sort | $\Theta(N\lg N)$ | $\Theta(N^2)$ | $\Theta(N\lg N)$ |

### 4-4 · Fibonacci numbers

[Generating](Divide/Generating.lean) works in formal power series over the reals. `recurrence` proves the generating-function identity. `rational_form` and `partial_fractions` justify the divisions by invertible series. `series_expansion` and `binet` recover the coefficients. `nearest_integer` proves the rounding formula for every natural index, including zero.

### 4-5 · Chip testing

[Chips](Divide/Chips.lean) allows arbitrary reports from bad chips. `impossible` constructs indistinguishable good sets for every $n\ge2$ under the weak promise that at most half are good. Given a strict good majority, `reduce_majority` preserves it using $\lfloor n/2\rfloor$ pair tests and keeping at most $\lceil n/2\rceil$ chips. `test_recurrence` and `findGood_spec` give a good chip in fewer than $n$ tests. For distinct chip identifiers, `classify_spec` proves correct labels in $n-1$ to $2n-2$ tests.

### 4-6 · Monge arrays

[Monge](Divide/Monge.lean) proves `adjacent_iff`, checks the sample matrix and repairs the exercise matrix by changing only the first row's third entry from 22 to 24. `monotone_minima` justifies restricting a search to the interval between neighboring leftmost minima. `solve_correct` proves the recursive algorithm, with zero-based indices. `fill_reads` bounds the work at each level by telescoping the scan intervals. For $n>0$, `work_recurrence` gives a child of $\lfloor m/2\rfloor$ rows plus at most $2m+n$ work. `work_bound` gives $4m+n(\lfloor\lg m\rfloor+1)$ for positive $m$, and `work_bigO` gives $4(m+n\lfloor\lg m\rfloor)$ when $m\ge2$. The extra term in the first bound accounts for searching a single row.

## Chapter notes · Akra–Bazzi

[Transform](Divide/Transform.lean) states the real-input recurrence (4.30) for a finite nonempty family with $a_i>0$ and $0<b_i<1$. It requires positive uniform bounds on the base interval, a nonnegative toll and uniform comparability of $f(u)$ and $f(x)$ for $b_i x\le u\le x$ on recursive steps. [Exponent](Divide/Exponent.lean) proves existence and uniqueness of $p$ satisfying $\sum_i a_i b_i^p=1$. [Integral](Divide/Integral.lean) proves the interval estimates. [`Akra.System.akraBazzi`](Divide/AkraBazzi.lean) then yields

$$
T(x)=\Theta\left(x^p\left(1+\int_1^x \frac{f(u)}{u^{p+1}}\,du\right)\right).
$$

The integral conclusion explicitly requires the density to be integrable on each interval $[1,x]$. The existence and uniqueness proof for $p$ is independent of this condition. The rounded integer example on p. 113 has a separate proof in `Trees.floor_thirds`.

[Notes](Divide/Notes.lean) checks two qualifications to the examples on p. 113. Even a uniformly bounded derivative does not ensure the stated comparison condition, as witnessed by $1+\sin x$. The logarithm also vanishes at one. `power_log_comparable` proves the comparison for $x^\alpha(\lg x)^\beta$ with arbitrary real exponents on a sufficiently large tail for each fixed shrink factor. This tail statement makes no integrability claim at one.
