# Chapter 31 · Number-Theoretic Algorithms

Lean 4 and Mathlib v4.19.0.

| Chapter section | Verified development |
| --- | --- |
| 31.1–31.4 | Divisibility, unique prime-power factorization, Euclid and extended Euclid with Bézout certificates, modular arithmetic, and a complete list of canonical solutions of a linear congruence with its exact size. |
| 31.5–31.7 | Constructive Chinese remainder theorem for a finite family and its ring equivalence, binary modular exponentiation and operation bound, Euler/Fermat identities, executable RSA key exponents and both compositions on every residue, including nonunits. |
| 31.8 | Executable Miller–Rabin, sound rejection for valid bases, and the chapter's half-witness bound for odd composites, including independent-trial counting. |
| 31.9 | Trial division and a prime factor list with the correct product, nontrivial square roots as divisor certificates, and fuel-bounded Pollard rho with checkpoint doubling and proper-divisor soundness. |
| Problems 31-1–31-4 | Binary GCD and its reduction bound, Euclid bit-cost estimates and Lamé's bound, three Fibonacci implementations, Euler's criterion, residue count and square roots when the prime is 3 modulo 4. |

The Pollard rho analysis verifies a returned divisor and characterizes fuel
exhaustion. The textbook random-map running-time heuristic and remaining
exercise-specific bounds, and the general classification of moduli with cyclic unit groups are outside the checked coverage. RSA results concern
the algebraic textbook construction.

From this directory run `lake exe cache get`, `lake build`,
`lake env lean Audit.lean`, and `lake env lean Examples.lean`.
