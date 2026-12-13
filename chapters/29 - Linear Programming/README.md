# Chapter 29 · Linear Programming

Lean 4 and Mathlib, pinned to v4.19.0. The mathematical statements are
parametric over an ordered field with finite index types.

| Section | Verified development |
| --- | --- |
| 29.1 | Standard and slack form equivalence, unique slack variables, variable splitting, and sign and equality conversions. |
| 29.2 | Shortest-path potentials and exact incidence-matrix constraints for minimum-cost flow and circulation. |
| 29.3 | Executable simplex iterations from a feasible dictionary, basis and objective preservation, degenerate ratio steps, and optimality when the iterator returns an optimum. |
| 29.4 | Weak duality, equality certificates, complementary slackness, dual-of-dual, and unboundedness and infeasibility certificates. |
| 29.5 | Auxiliary program and equivalence between primal feasibility and attaining zero in Phase I. |

The simplex runner takes finite fuel. The proof of Bland termination and the
full Phase I handoff are pending, as are strong duality as an existence theorem,
full Farkas separation, a general multicommodity-flow encoding, and remaining
exercises.

Run `lake exe cache get`, `lake build`, `lake env lean Audit.lean`, and
`lake env lean Examples.lean` from this directory.
