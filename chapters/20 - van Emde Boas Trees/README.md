# Chapter 20 — van Emde Boas Trees

Lean 4 formalization accompanying *Introduction to Algorithms*, third edition.

| Material | Formalized results |
| --- | --- |
| §20.1 Preliminary approaches | Direct-address operations and tight scan bounds, binary occupancy trees, two-level clusters, multiplicities and payloads, and strict successor in a search tree for an arbitrary query. |
| §20.2 Proto-vEB | Executable recursive construction and operations, cluster/summary invariants and query specs, counted variant and work bounds. |
| §20.3 vEB trees | Executable min/max-cached trees with summary and clusters, width decomposition, and search and update correctness under the recursive validity invariant, with operation-specific descent bounds. The variants module adds direct-address payload cells with a verified membership invariant and verifies unchecked-operation counterexamples and the unequal-split width bound. |
| 20-1 Space | Dense allocation is linear in the universe size. The sparse implementation creates an empty tree in constant modeled work and has an insertion-only allocation bound. |
| 20-2 y-fast tries | Prefix search and its probe bound, bucket routing and binary search, and bucket repair and space accounting. Complete correctness of the grouped neighbor operations and an end-to-end dynamic implementation with the claimed hashing and balanced-bucket costs remain unverified. |

The sparse vEB reference uses association lists for its cluster dictionary. Its abstract recursive-level and dictionary-call bounds use constant-cost slots or the problem's hashing assumptions.

Problem 20-1(f) asks for a linear-space bound uniform in the universe. `SpaceCounterexample.no_uniform_linear_space` gives insertion-only traces with triangular growth in explicitly allocated nodes. The universe grows with the witness, and the result counts separate node occurrences.

Run from this directory in a repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```
