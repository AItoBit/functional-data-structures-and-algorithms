# 2. Sorting

Lean 4 formalization of Chapter 2 by Tobias Nipkow and Christian Sternagel in *Functional Data Structures and Algorithms*. Import `Sorting` to access the development.

| Section | Lean development |
| --- | --- |
| 2.1–2.2 | Sorting specification, insertion sort, multiset preservation, sortedness, and a quadratic bound |
| 2.3 | First-pivot quicksort with equal elements sent to the right partition, plus correctness |
| 2.4 | Top-down merge sort, merge correctness, and the $k2^k$ comparison bound for $2^k$ elements |
| 2.5 | Bottom-up merge sort, pairwise merge passes, and comparison bounds for equally sized runs |
| 2.6 | Natural merge sort with mutually recursive run detection, difference lists, and ceiling-log comparison bounds |
| 2.7–2.8 | Uniqueness, extensional equality of the five sorts, and stability of keyed insertion sort |
| 2.9 | Solutions to Exercises 2.1–2.7, including exact worst-case costs, accumulator quicksort, three-way partitioning, alternative merge passes, and stable keyed variants |

The cost proofs use the book's models. Insertion sort counts calls. Merge-sort bounds count comparisons. Exercise 2.4 uses the stated quicksort recurrence and Appendix B.1's filter cost. For a list of length $n$, the exact worst cases are $(n+1)(n+2)/2$ for insertion sort and $2n^2+2n+1$ for the exercise's quicksort cost. Natural merge sort takes exactly $n-1$ comparisons on already sorted nonempty inputs.

Section 2.5 names the accumulator variants before Exercise 2.6 introduces them. The Lean development proves the original pass properties in `Sorting.Merge` and the accumulator versions in `Sorting.Exercises`. The probabilistic quicksort estimates are background cited by the chapter.

## Build

From this directory, with Elan installed:

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Multiset.Basic Mathlib.Algebra.Order.Ring.Nat Mathlib.Data.Nat.Log Mathlib.Data.Set.Basic Mathlib.Order.Basic
lake build
```

Lean and Mathlib are pinned to v4.19.0.
