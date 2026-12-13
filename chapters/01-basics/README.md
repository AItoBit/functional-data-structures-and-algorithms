# 1. Basics

Lean 4 companion to Tobias Nipkow’s Chapter 1 in *Functional Data Structures and Algorithms*.

| Section | Lean development |
| --- | --- |
| 1.1 Programs | Total recursive definitions, constructor matching, and local bindings |
| 1.2 Types | Booleans, numbers and casts, sets, lists, options, products, unit, function update, and multisets |
| 1.3 Notation | Lean notation for implication, conjunction, list length, powers, and set comprehensions |
| 1.4 Proofs | Structural induction for append and computation induction for Euclid’s algorithm |
| 1.5 Running Time | Compositional call counting, value preservation, exact reversal costs, and conditional bounds |

For a list of length $n$, append and accumulator-based reversal cost $n+1$ calls. Naive reversal costs $(n+1)(n+2)/2$ calls, including the empty-list call, and is bounded by $(n+1)^2$. The proofs charge one unit per user-defined recursive call. The machine-cost bounds assume a uniform bound on the work charged to each call.

The append derivation uses the chapter’s stated convention that constructors cost zero. Its entry into the recursive append equation accounts for the extra unit in the final recurrence.

## Build

With Elan installed, run these commands from this directory.

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Algebra.BigOperators.Group.Multiset.Basic Mathlib.Data.Set.Basic
lake build
```

The project pins Lean and Mathlib to v4.19.0.
