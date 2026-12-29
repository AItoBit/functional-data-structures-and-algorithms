import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Two Fourier outputs for one product" =>
%%%
tag := "ch30"
%%%

[Polynomials and the FFT](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/30%20-%20Polynomials%20and%20the%20FFT)

Why can one multiplication contribute to two different entries of a discrete Fourier transform?

Read the input as polynomial coefficients in increasing order of degree. Entry `k` of the transform evaluates the polynomial at the `k`th power of a chosen root `w`. The chapter uses positive exponents. This convention determines which entries acquire a positive or negative imaginary part.

Group the even powers of the variable into one polynomial and the odd powers into another. At an input `z`, the result is the even polynomial at `z²` plus `z` times the odd polynomial at `z²`. Replacing `z` by its negative leaves both smaller evaluations unchanged and reverses just the sign on the odd contribution. The paired sum and difference form a butterfly.

# Four samples on the unit circle

Use coefficients `[1, 2, 3, 4]` and the imaginary unit `i` as the fourth root. The even polynomial has coefficients `[1, 3]`, while the odd polynomial has coefficients `[2, 4]`. At the squared input 1 they yield 4 and 6. One butterfly gives 10 at the original input 1 and −2 at the input −1.

At the squared input −1 the smaller polynomials both yield −2. Multiplying the odd result by `i` gives −2i. The paired outputs are −2 − 2i at `i` and −2 + 2i at `−i`. In index order, the first butterfly fills positions 0 and 2, and the second fills 1 and 3. The check below isolates the real pair.

```lean
example : (4 + 6 : Int) = 10 ∧ (4 - 6 : Int) = -2 := by
  decide
```

# The sign change in the upper half

[`radixFFT_correct`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/30%20-%20Polynomials%20and%20the%20FFT/PolynomialFFT/Radix.lean#L141)

```
theorem radixFFT_correct (d : ℕ) (w : R) (a : Fin (2^d) → R)
    (root : ∀ t, d = t+1 → w^(2^t) = -1) (k : Fin (2^d)) :
    (radixFFT d w a).get k = dft w a k.val
```

For a length that is a power of two, the proof inducts on the exponent. A single coefficient needs no arithmetic. At a larger length `2n`, assume `w` raised to `n` equals −1 in the commutative ring of coefficients. Squaring the root supplies the matching condition for the recursive transforms whenever their length exceeds one.

Split the defining sum by parity. The induction hypotheses identify the two stored arrays with the smaller transforms. For an index below `n`, substitution immediately gives the sum branch. For an index `j + n`, the smaller transforms repeat because the squared root raised to `n` is 1. The remaining power of `w` changes sign, giving the difference branch.

The proof uses exact ring identities. Floating-point implementations need a separate error analysis, especially when nearly equal terms cancel.

# Practice

Change only the first coefficient from 1 to 2. Which outputs change?

*Solution.* All four increase by 1. The constant term contributes the same amount at every evaluation point.
