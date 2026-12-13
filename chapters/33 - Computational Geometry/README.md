# Chapter 33 · Computational Geometry

Part of the [Lean 4 project](../../README.md), following CLRS, third edition.
The project uses Lean and Mathlib v4.19.0.

| Section | Verified development |
| --- | --- |
| 33.1 | Orientation and polar order, closed segment intersection including collinear and degenerate cases, ray crossings, signed polygon area, and collinear triple detection. |
| 33.2 | Complete slab sweep using sorted active segments and adjacency tests. A separate endpoint-update implementation has soundness and a local comparison bound. |
| 33.3 | Executable Graham scan and Jarvis march with exact extreme-vertex specifications. Includes convex and maximal layer peeling and a sorting reduction. |
| 33.4 | Balanced divide and conquer, 8-cell packing and the seven-successor strip test, exact rational correctness, and a measured comparison bound. |

The complete slab sweep rebuilds its active order. Its proof does not give
the textbook balanced-tree runtime. The global planar-region interpretation,
some layer complexity results, and remaining exercises are outside the checked coverage. The stick-removal problem has a verified
projected crossing test and a dependency-order algorithm.

Run the commands below from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Examples.lean
```
