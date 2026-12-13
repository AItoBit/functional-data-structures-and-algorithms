# 11 · Hash Tables

Lean 4 formalization of Chapter 11 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein. Build from this directory within the repository checkout. The direct-address dictionary for duplicate keys reuses the verified doubly linked list from Chapter 10.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

The audit traverses the proof dependencies of all chapter modules. Examples run representative data structures and hash functions.

| Material | Lean development |
| --- | --- |
| §11.1 and 11.1-1 to 11.1-4 | `Direct` proves search, insert, delete, maximum, and bit-vector semantics. `DuplicateDirect` uses object handles for duplicate keys. `Sparse` verifies validity and lookup through insertion and swap-last deletion with arbitrary uninitialized backing cells. |
| §11.2 and 11.2-1 to 11.2-6 | `Chaining` and `ChainProbability` cover ordered and unordered scans, the insertion trace, collisions, successful and unsuccessful search, and the same-bucket pigeonhole witness. `ChainPacked` models in-array free slots and relocation. `ChainSampling` gives finite-tape uniform selection, geometric termination, and an unbounded expected work bound. |
| §11.3 and 11.3-1 to 11.3-6 | `HashMethods` covers division, streaming string arithmetic, cached hashes, multiplication, and the numerical examples. The universal hashing modules cover expected collisions, affine hashing over a prime field, the lower bound on ε, and polynomial evaluation. |
| §11.4 and 11.4-1 to 11.4-5 | `OpenAddress` and the probe modules cover tombstones, search reachability, all three sample insertion tables, the exact double-hashing cycle, expected probe bounds, and the unique nonzero load-factor solution to the equation between the two upper bounds, between 0.715 and 0.716. |
| §11.5 and 11.5-1 | `PerfectProbability` gives the expected secondary storage and collision bounds. `PerfectTable` verifies two-level array lookup in at most two probes and an affine construction with fewer than 5n array slots, and finite retry bounds. `Birthday` gives the exact no-collision probability, its exponential upper bound, and zero probability beyond capacity. |
| 11-1 Longest probe | `ProbeLongest` gives per-insertion tails, the maximum tail, and the logarithmic expected maximum bound under the stated marginal model. |
| 11-2 Largest chain | The occupancy modules give the binomial slot law, factorial bounds, and the O(log n / log log n) expected maximum under independent uniform slot assignments. |
| 11-3 Quadratic probing | `ProbeSchedules` proves the triangular increments are quadratic and visit every slot exactly once over the first complete cycle on a power-of-two table. |
| 11-4 Authentication | `Authentication` and `UniformAuth` prove the finite-fiber counts for linear and affine families and the bound for an arbitrary replacement strategy depending on the intercepted tag. |

## Models and proof scope

Array-access, pointer-operation, and probe bounds use the specified mathematical cost models. Open-address probe expectations use uniform permutations and the insertion-history model. The two-level perfect table is verified once the hash functions have been selected. In-array chaining includes executable free-list and relocation procedures, local rewiring proofs, a metered predecessor scan, and an expected relocation-charge bound. Whole-store correctness for alien relocation and deletion remains a separate proof obligation.
