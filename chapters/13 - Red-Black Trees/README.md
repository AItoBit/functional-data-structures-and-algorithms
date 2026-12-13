# 13 · Red-Black Trees

Lean 4 formalization of Chapter 13 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein.

The treap expectation proof reuses the uniform-permutation construction from Chapter 12. Build from this directory within the repository checkout.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

| Material | Lean development |
| --- | --- |
| §13.1 | Black-height and root invariants, the logarithmic height bound, all three complete-tree colorings, the raw-insertion example, absorption into equal-depth 2–3–4 trees, sharp size bounds, and fixed-size red/black ratio extrema by finite shape enumeration. |
| §13.2 | Left and right rotations, exact rotation count, depth effects, linear bidirectional conversion through a right vine, and a quadratic bound for right-only conversion. |
| §13.3 | Executable insertion and all six exercises. The code follows the recolor, outer, and inner cases, with at most two rotations. |
| §13.4 | Executable deletion and all seven exercises. The code propagates a single black deficit, checks the four repair cases, and performs at most three rotations. A separate transplant model checks the physical pointer rewrite, including the sentinel parent field. |
| 13-1 | Persistent path copying, the propagation of copies with exact parent pointers, and logarithmic red-black update charges. |
| 13-2 | Black-height-guided join, greatest eligible join site, cached black-height maintenance, and strict and nondecreasing separator contracts. |
| 13-3 | AVL Fibonacci height bound, cached local balance, correct insertion, and at most two rotations. |
| 13-4 | Treap uniqueness, rotation-based insertion, equivalence to priority-ordered BST insertion, exact rotation counts by spine lengths, and the indicator and probability calculation. Uniform distinct priority ranks give logarithmic expected height and corresponding upper work bounds for arbitrary searches and insertions. |

The main update algorithms use immutable trees and carry repair state on the recursive path. Deletion is verified as a keyed update. Its functional result and the separate sentinel-pointer transplant specification have their own contracts. Rotation conversion preserves inorder records. A separate theorem gives the uncolored BST conversion. Resource bounds count visits, local rotations, and path-copy work in the stated models.

The constant expected rotation bound for a randomized insertion uses the stated interval marginals. The interval permutation count provides those local probabilities. The linkage from a single global priority permutation to every interval marginal remains a separate proof obligation.
