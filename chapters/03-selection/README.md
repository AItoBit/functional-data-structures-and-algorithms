# 3. Selection

Lean 4 formalization of Chapter 3 by Manuel Eberl in *Functional Data Structures and Algorithms*. Import `Selection` for the whole development. The public selection functions use zero-based ranks and return `none` for ranks outside the list.

| Source | Lean development |
| --- | --- |
| Theorems 3.1–3.2 and Lemma 3.3 | Rank uniqueness, correctness of sorted indexing, and invariance under permutations |
| §3.1 | Ordered append, the arbitrary-pivot recurrence, terminating first-pivot Quickselect, and the lower median |
| §3.2 | Chopping, membership and cardinality of chunk medians, and both median-of-medians pivot bounds |
| §§3.3–3.4 | Executable median-of-medians selection, correctness, termination, the Appendix B.2 cost model, and the bound in (3.14) |
| §3.5 | Akra–Bazzi light, its application to the rounded recurrence, and a uniform bound of `1000 * n + 483` calls |
| Exercises 3.1–3.8 | One-pass fixed-rank selection, integer input sensitivity, reduction to a median, minimum cutoff, an infinite tightness family, and general chunk sizes |

The implementation uses the verified insertion sort from Chapter 2 for groups of at most five and for inputs of length at most twenty. The cost function counts the valid-rank routine in the book's call-count model. It excludes the public wrapper's rank check and the work of recording the counts. The first-pivot Quickselect discussion and the chapter notes cite probabilistic estimates and Introselect as background.

Equation (3.1) uses a strict bound on the number of larger elements, and the Lean specification follows that display. In (3.12), an even number of chunk medians can have exactly half strictly above the lower median. The proof uses the valid non-strict half bound, which still implies Theorem 3.6. For termination, cutoff one already suffices. Cutoff twenty also allows the chapter's relaxed recurrence to decrease directly.

## Build

With Elan installed, run from this directory. The sibling `../02-sorting` project supplies insertion sort.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Multiset.Basic Mathlib.Data.Real.Archimedean Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
```

Lean and Mathlib are pinned to v4.19.0.
