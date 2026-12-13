# Chapter 32 · String Matching

Part of the [Functional Data Structures and Algorithms in Lean 4](../../README.md)
project, following *Introduction to Algorithms* (CLRS), third edition.

Lean 4 and Mathlib v4.19.0. The four chapter algorithms use zero-based shifts.
The shared predicate `MatchAt` accepts an empty pattern at every boundary
through the end of the text, including an empty text.

| Section | Verified development |
| --- | --- |
| 32.1 | Naive matching, exact worst-case comparison count, finite uniform average for one alignment, and a linear-comparison matcher for a pattern of distinct symbols. |
| 32.2 | Executable rolling Rabin–Karp, exact rechecking of hash hits, collision and comparison bounds, shared rolling windows for several patterns, two-dimensional matching, and prime-field file fingerprints. |
| 32.3 | Longest prefix–suffix invariant, dense finite-alphabet automata, complete match detection, and fast table construction via failure links, and a shared two-pattern state space. |
| 32.4 | Array-based KMP preprocessing and matching, exact occurrence specification, and amortized comparison bounds, with cyclic rotation and shortcut links. |
| Wildcards and repetition | Arbitrary-length gaps via dynamic programming and a compiled DFA, and exact repetition factors with a safe-shift matcher and a uniform bound of 3 on the expected maximum binary repetition factor. |

Runtime statements count the operations specified in each module. Rabin–Karp's
deterministic comparison bound does not establish an expected running-time
bound for all choices of hash parameters. Wildcard DFA matching is linear in
the text length after compilation, which can require exponentially many
states. The repetition matcher verifies its comparison count during the scan. Its
exhaustive factor preprocessing does not establish the chapter’s linear
preprocessing bound.

From this directory run `lake exe cache get`, `lake build`,
`lake env lean Audit.lean`, and `lake env lean Examples.lean`.
