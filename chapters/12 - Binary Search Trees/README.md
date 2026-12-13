# 12 · Binary Search Trees

Lean 4 formalization of Chapter 12 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

| Material | Lean development |
| --- | --- |
| §12.1 | Strict inorder invariant, all five example heights, explicit-stack inorder, recursive preorder and postorder, and the comparison-sorting reduction. |
| §12.2 | Recursive and iterative search, extrema, predecessor and successor, the five search traces, the minimal six-node Bunyan counterexample, and the amortized successor-walk bounds. |
| §12.3 | Insertion, both deletion replacement policies, noncommutativity, exact insertion/search comparison counts, and tree-sort bounds and witnesses. The successor-threaded representation includes executable operations and a proved search refinement. |
| §12.4 | Random height under actual uniform permutations, exponential moments, the distinct three-key distributions, a deep-comb example, and a high-probability quicksort comparison bound. |
| 12-1 | Equal-right, alternating, same-key bucket, and fair-coin insertion, with exact or two-sided work bounds. |
| 12-2 | Bit-string tries, lexicographic enumeration, and a linear input/output work model. |
| 12-3 | Total and expected path length, the exact harmonic formula, and the exact comparison multiset shared by BST insertion and stable first-pivot quicksort. |
| 12-4 | Counting binary shapes, the Catalan recurrence and binomial formula, the formal power series square-root form, and an explicit relative Stirling error bound. |

The basic strict-order contracts use distinct keys. Equal-key insertion has its own cost models. Heights in the core count internal nodes on a longest branch. The printed exercise heights use edges between internal nodes. The successor-threaded update proofs cover local steps and visit budgets. Full threaded insertion and deletion invariant preservation remains a separate proof obligation.
