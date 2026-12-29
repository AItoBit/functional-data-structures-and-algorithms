# Functional Data Structures and Algorithms in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-formalization-purple)](https://github.com/leanprover-community/mathlib4)

A chapter-by-chapter formalization of algorithms, data structures, and computational mathematics in **Lean 4**, using Mathlib.

[**Study guide PDF**](https://github.com/AItoBit/functional-data-structures-and-algorithms/raw/refs/heads/main/book/StudyGuide.pdf) · [**Read online**](https://aitobit.github.io/functional-data-structures-and-algorithms/) · [**Source atlas PDF**](https://github.com/AItoBit/functional-data-structures-and-algorithms/raw/refs/heads/main/book/Algorithms.pdf) · [**Verso HTML**](https://aitobit.github.io/functional-data-structures-and-algorithms/verso/) · [**Build the book**](book/)

Start with the **286-page study guide**. Part 0 explains the notation. Each of the 35 chapters follows a problem from its specification and worked trace to a mathematical statement, a proof in words and the corresponding Lean proof. Try the three exercises before turning to the solutions. The coverage maps collect each project's assumptions and open work.

The **3,509-page source atlas** contains all 1,026 Lean files. In the searchable reader, open a module marked with notes to see explanations above selected declarations. The [verification report](book/Verification.md) distinguishes example checks, editorial coverage and project builds. The [source inventory](book/coverage.json) gives hashes and atlas page ranges.

This project follows *Introduction to Algorithms*, third edition (CLRS), by Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein. Its goal is to turn textbook definitions, algorithms, correctness arguments, complexity bounds, and selected exercises into precise, machine-checkable mathematical developments.

## Objectives

- Implement algorithms and data structures using functional programming.
- Formalize specifications, invariants, termination, and correctness.
- Develop explicit cost models and prove complexity bounds where covered.
- Formalize randomized algorithms, graph theory, and numerical and number-theoretic methods.
- Prefer complete kernel-checked proofs without `sorry`, `admit`, or newly introduced axioms.
- Document assumptions, limitations, and outstanding results at chapter level.

## Chapter index

All 35 chapters have a Lean development under `chapters/`, with 1,026 `.lean` files in total. The counts include library modules, audit scripts, and examples where present. See each chapter README for verified results, assumptions, and remaining gaps.

| Chapter | Topic | Lean files | Status |
| --- | --- | ---: | --- |
| 01 | [The Role of Algorithms in Computing](chapters/01%20-%20The%20Role%20of%20Algorithms%20in%20Computing/) | 7 | Lean development available |
| 02 | [Getting Started](chapters/02%20-%20Getting%20Started/) | 12 | Lean development available |
| 03 | [Growth of Functions](chapters/03%20-%20Growth%20of%20Functions/) | 18 | Lean development available |
| 04 | [Divide-and-Conquer](chapters/04%20-%20Divide-and-Conquer/) | 30 | Lean development available |
| 05 | [Probabilistic Analysis and Randomized Algorithms](chapters/05%20-%20Probabilistic%20Analysis%20and%20Randomized%20Algorithms/) | 41 | Lean development available |
| 06 | [Heapsort](chapters/06%20-%20Heapsort/) | 34 | Lean development available |
| 07 | [Quicksort](chapters/07%20-%20Quicksort/) | 43 | Lean development available |
| 08 | [Sorting in Linear Time](chapters/08%20-%20Sorting%20in%20Linear%20Time/) | 58 | Lean development available |
| 09 | [Medians and Order Statistics](chapters/09%20-%20Medians%20and%20Order%20Statistics/) | 46 | Lean development available |
| 10 | [Elementary Data Structures](chapters/10%20-%20Elementary%20Data%20Structures/) | 27 | Lean development available |
| 11 | [Hash Tables](chapters/11%20-%20Hash%20Tables/) | 36 | Lean development available |
| 12 | [Binary Search Trees](chapters/12%20-%20Binary%20Search%20Trees/) | 33 | Lean development available |
| 13 | [Red-Black Trees](chapters/13%20-%20Red-Black%20Trees/) | 31 | Lean development available |
| 14 | [Augmenting Data Structures](chapters/14%20-%20Augmenting%20Data%20Structures/) | 41 | Lean development available |
| 15 | [Dynamic Programming](chapters/15%20-%20Dynamic%20Programming/) | 44 | Lean development available |
| 16 | [Greedy Algorithms](chapters/16%20-%20Greedy%20Algorithms/) | 39 | Lean development available |
| 17 | [Amortized Analysis](chapters/17%20-%20Amortized%20Analysis/) | 18 | Lean development available |
| 18 | [B-Trees](chapters/18%20-%20B-Trees/) | 21 | Lean development available |
| 19 | [Fibonacci Heaps](chapters/19%20-%20Fibonacci%20Heaps/) | 25 | Lean development available |
| 20 | [van Emde Boas Trees](chapters/20%20-%20van%20Emde%20Boas%20Trees/) | 33 | Lean development available |
| 21 | [Data Structures for Disjoint Sets](chapters/21%20-%20Data%20Structures%20for%20Disjoint%20Sets/) | 30 | Lean development available |
| 22 | [Elementary Graph Algorithms](chapters/22%20-%20Elementary%20Graph%20Algorithms/) | 33 | Lean development available |
| 23 | [Minimum Spanning Trees](chapters/23%20-%20Minimum%20Spanning%20Trees/) | 38 | Lean development available |
| 24 | [Single-Source Shortest Paths](chapters/24%20-%20Single-Source%20Shortest%20Paths/) | 45 | Lean development available |
| 25 | [All-Pairs Shortest Paths](chapters/25%20-%20All-Pairs%20Shortest%20Paths/) | 26 | Lean development available |
| 26 | [Maximum Flow](chapters/26%20-%20Maximum%20Flow/) | 35 | Lean development available |
| 27 | [Multithreaded Algorithms](chapters/27%20-%20Multithreaded%20Algorithms/) | 17 | Lean development available |
| 28 | [Matrix Operations](chapters/28%20-%20Matrix%20Operations/) | 10 | Lean development available |
| 29 | [Linear Programming](chapters/29%20-%20Linear%20Programming/) | 10 | Lean development available |
| 30 | [Polynomials and the FFT](chapters/30%20-%20Polynomials%20and%20the%20FFT/) | 21 | Lean development available |
| 31 | [Number-Theoretic Algorithms](chapters/31%20-%20Number-Theoretic%20Algorithms/) | 18 | Lean development available |
| 32 | [String Matching](chapters/32%20-%20String%20Matching/) | 28 | Lean development available |
| 33 | [Computational Geometry](chapters/33%20-%20Computational%20Geometry/) | 39 | Lean development available |
| 34 | [NP-Completeness](chapters/34%20-%20NP-Completeness/) | 17 | Lean development available |
| 35 | [Approximation Algorithms](chapters/35%20-%20Approximation%20Algorithms/) | 22 | Lean development available |

## Recent chapters

| Chapter | Verified highlights | Open work |
| --- | --- | --- |
| 32 | Naive matching, Rabin–Karp, finite automata, and KMP agree with the shared match specification. | Linear preprocessing for the repetition matcher. |
| 33 | Exact segment intersection, Graham scan and Jarvis march, and the seven-neighbor closest-pair algorithm. | Completeness and runtime for the textbook balanced-tree sweep implementation. |
| 34 | TM2 complexity definitions, circuit-to-CNF encoding, and reductions for clique, vertex cover, TSP, and subset-sum. | Unconditional Cook–Levin and the vertex-cover-to-Hamiltonian-cycle reduction. |
| 35 | Approximation guarantees for vertex cover, metric TSP, set cover, MAX-3-SAT, subset-sum, bin packing, list scheduling, and knapsack. | Polynomial-time MST construction in the standalone metric TSP pipeline. |

## Repository structure

Build each chapter from its own Lake project directory. Some chapters import sibling chapters, so keep the full repository checkout.

```text
chapters/
  01 - The Role of Algorithms in Computing/
    README.md
    Role.lean
    Role/
    lakefile.toml
    lake-manifest.json
    lean-toolchain
  ...
  31 - Number-Theoretic Algorithms/
  ...
  35 - Approximation Algorithms/
```

Many chapters also provide `Audit.lean` and `Examples.lean` for inspecting theorem dependencies and checking representative examples. Refer to the individual chapter README for exact coverage and commands.

## Getting started

Install [Elan](https://github.com/leanprover/elan), the Lean toolchain manager, and Git. Lean and Mathlib versions are pinned by each chapter's project configuration.

```bash
git clone https://github.com/AItoBit/functional-data-structures-and-algorithms.git
cd functional-data-structures-and-algorithms
cd "chapters/31 - Number-Theoretic Algorithms"
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Examples.lean
```

Use the chapter-specific README for other projects. There is no root-level Lake project at present.

## Proof standards and verification

The intended standard is explicit definitions, precise theorem statements, and reproducible Lean builds. Proofs may use established Lean and Mathlib results, but should not introduce unproved mathematical assumptions to discharge textbook claims.

A useful review workflow is to run the chapter build, inspect its audit files where present, and use Lean's `#print axioms` command on important theorems. Distinguish algorithm correctness from complexity guarantees, and distinguish verified results from textbook heuristics or open obligations.

Chapter READMEs record the scope of each formalization. Coverage varies by theorem, algorithm, and exercise.

## Contributing

Contributions are welcome: additional proofs, executable implementations, stronger specifications, complexity results, and corrections to chapter documentation.

Please include the relevant chapter or exercise reference, explain any modeling assumptions, run the affected chapter's build, and document remaining limitations. Keep contributions and documentation in English.

## References

- Cormen, Leiserson, Rivest, and Stein. *Introduction to Algorithms*, 3rd ed., MIT Press, 2009.
- [Lean 4](https://lean-lang.org/)
- [Mathlib](https://github.com/leanprover-community/mathlib4)
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)

---

Maintained by [AItoBit](https://github.com/AItoBit).
