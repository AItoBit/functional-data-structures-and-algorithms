# Chapter 34 · NP-Completeness

Part of the [Lean 4 project](../../README.md), following CLRS, third edition.
The project uses Lean and Mathlib v4.19.0.

| Section | Verified development |
| --- | --- |
| 34.1–34.3 | Concrete finite-alphabet TM2 definitions of P, NP, and many-one polynomial reductions. Polynomial output size follows from timed stack semantics. A composition interface proves closure, reduction transitivity, and collapse from a complete problem in P. |
| 34.4 | Executable circuit evaluation, circuit-to-CNF equivalence, exact-three-literal padding, and bounded-verifier hardware tableaux with clause-size bounds. |
| 34.5 | Satisfiability-to-clique occurrence construction, graph complement reductions for independent set and vertex cover, a Hamiltonian threshold for TSP, and an indexed integer subset-sum reduction by decimal digits. |

The machine composition interface has explicit hypotheses. A uniform compiler
from polynomial-time Turing-machine verifiers to bounded circuits,
unconditional Cook–Levin, and the vertex-cover-to-Hamiltonian-cycle gadget
proof are outside the checked coverage. The semantic reduction proofs
establish preservation of yes and no instances.
The Hamiltonian reduction uses edge costs 1 and 2, with threshold the
number of vertices. The subset-sum reduction retains item indices when
different items have the same encoded value. Under the chapter’s variable-occurrence
and polarity conditions, the encoded items form a set of distinct naturals.

Run `lake exe cache get`, `lake build`, `lake env lean Audit.lean`, and
`lake env lean Examples.lean` from this directory.
