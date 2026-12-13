# Chapter 30 · Polynomials and the FFT

Lean 4 and Mathlib v4.19.0.

| Chapter section | Verified development |
| --- | --- |
| 30.1 | Coefficient and point-value representations, addition and convolution, Horner evaluation and synthetic division, Lagrange interpolation, the minimum number of distinct samples, coefficient reversal, and counting Cartesian sums. |
| 30.2 | Positive-exponent finite DFT, roots of unity and halving, reciprocal inverse with both round trips, executable radix-2 and radix-3 FFTs, padded polynomial multiplication, and explicit arithmetic bounds. |
| 30.3 | Involutive bit reversal, iterative array stages and a final-bit-reversal alternative with shared twiddles, agreement with recursive FFT and the DFT, and arithmetic operation counts. |
| Problems | Three-product multiplication identity, FFT Toeplitz-vector and matrix multiplication, chirp transform correctness, commutation of transforms on arbitrary axes, all derivatives from one product, a product/remainder tree for multipoint evaluation, and transforms on prime modular grids. |

The iterative algorithm uses fresh arrays per stage. The multipoint arithmetic
complexity model assumes the chapter's fast multiplication and remainder
bounds. Several advanced exercises remain partial, including the circuit-fault
diagnosis, the chirp preprocessing cost, and arbitrary-dimensional FFT costs.

Exercise 30.2-6 prints an even-length hypothesis. At length 6 and parameter 1,
its modulus is 9, so the scale factor 6 is not invertible. The module
`Modular` checks this counterexample, and `DyadicRing` verifies the construction
for power-of-two lengths.

From this directory run `lake exe cache get`, `lake build`,
`lake env lean Audit.lean`, and `lake env lean Examples.lean`.
