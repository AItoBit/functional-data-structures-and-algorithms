# 14 · Augmenting Data Structures

Lean 4 formalization of Chapter 14 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein. Build from this directory within the repository checkout. The cached update proofs reuse the red-black tree model and verified repairs in Chapter 13.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

| Material | Lean development |
| --- | --- |
| §14.1 | Cached subtree sizes, rank and selection with exact visit bounds, iterative selection, the Figure 14.1 traces, successor by rank, rank maintenance under updates, inversion counting with duplicate values, and chord intersections modeled by interleaving endpoints in circular order. |
| §14.2 | Generic cached red-black updates with consistency and erasure proofs, constant local recomputation, extrema and neighbor threads, local black-height cache repair, a linear-write depth witness, associative inorder folds, and output-sensitive range enumeration. |
| §14.3 | Interval maximum maintenance, closed and open overlap search, the minimum-low match, output-sensitive reporting, exact interval lookup, minimum gap, and rectangle detection by sweep with a cached interval index. Sorting and sweep visits have separate work counts. |
| 14-1 | An endpoint attaining the maximum overlap and prefix-maximum summaries for a dynamic interval collection. |
| 14-2 | Circular Josephus elimination by an amortized queue and by selection plus deletion in a size-augmented red-black tree. |

## Models

The cache algebra uses one summary read per child and one summary combination per rebuilt node. The cached insertion and erasure algorithms mirror the corresponding Chapter 13 operations, including their visit and rotation counts. Logarithmic work bounds use a constant-cost summary combination. The key-based cache algebra is color-insensitive. Color-aware recomputation from child records is verified separately for local rotation and ancestor repair. Pointer hops, comparisons, writes, and visits are counted in their stated models.

The core order-statistic API uses zero-based ranks. The textbook selection examples use a one-based wrapper. Closed overlap includes endpoint contact. Open-overlap membership uses dense ordered coordinates and proper intervals. The minimum-gap and maximum-overlap developments use integer keys or endpoints. Minimum gap is infinite for sets with fewer than two keys. Interval reporting counts all nonempty cache probes, including rejected subtrees, and uses an output bound with k+1 so it also applies when there are no matches.
