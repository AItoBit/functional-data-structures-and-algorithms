# Chapter 28 · Matrix Operations

Lean 4 and Mathlib, pinned to v4.19.0.

| Section | Verified development |
| --- | --- |
| 28.1 | LU/LUP and triangular-substitution code from Chapter 27, a factored-system certificate, uniqueness for nonsingular matrices, and the factorization determinant identity. |
| 28.2 | Multiplication reductions from squaring and inversion, Schur factorization and determinant, and inversion via the conjugate transpose over a field with involution. |
| 28.3 | Positive diagonal and principal-submatrix closure for SPD matrices, SPD invertibility and Schur closure, Gram quadratic identities, least-squares optimality and uniqueness, and the four Penrose identities in the full-column-rank setting. |
| Problems 28-1 and 28-2 | Tridiagonal sweep and back-substitution correctness under nonzero pivots, and cubic Hermite interpolation with natural boundary and unequal-spacing matching equations. |

The tridiagonal reference recomputes sweep prefixes, so the executable solver
does not establish the textbook linear runtime. The global LUP implementation
invariant, recursive inverse runtime, spline solve runtime, and several
exercises remain outside the checked coverage.

Keep Chapter 27 at its original sibling path. From this directory run
`lake exe cache get`, `lake build`, `lake env lean Audit.lean`, and
`lake env lean Examples.lean`.
