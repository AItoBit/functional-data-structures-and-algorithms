# Study edition · 29 December 2026

This edition covers selected material from CLRS, third edition. It reproduces the [Lean source snapshot](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters) and includes 35 worked mathematical arguments. The chapter maps report each project's stated results and gaps. The publication checks below concern this edition.

## Checks run on Windows

| Check | Result |
| --- | --- |
| `lake build Book` | Passed with Lean 4.19.0 and Verso `1cd32e2f2a8d4bf66b53ded8f61ff33916553f0c`. This elaborates the introductory Lean blocks. |
| `lake env lean --run Main.lean` | Exported the manual, HTML and document tree. Verso treats chapter files as verbatim text. |
| `python edition.py` | Generated a 286-page study guide, a 3,509-page source atlas, a portable reader and a [file inventory](coverage.json) from 1,026 Lean files and 146,017 lines. |
| `python check_edition.py --published` | Matched the rebuilt editions against the published copies. Checked the 35 featured statements, arguments and formal proof excerpts, exercises, maps, HTML listings and 3,378 pages of source. Validated 11,541 links in the atlas. |
| Offline reader in Edge | Searched for `insertionRun`, opened the declaration, toggled the notes, wrapped the source lines and tested coverage and navigation at desktop and phone widths. |

The project manifests pin Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In the Chapter 1 directory, the following commands exercised the actual insertion machine and instantiated its correctness theorem.

```sh
lake exe cache get Mathlib.Algebra.Order.Ring.Nat
lake build Role.Algorithms
lake env lean ../../book/practice/Insertion.lean
```

With pending input `[3,1,3]` and an empty accumulator, three units of fuel produced `none` and four produced `some [1, 3, 3]`. Both example proofs passed. The dependency report for `CLRS.Role.insertionRun` contained only `propext` and `Quot.sound`. On Windows, a short path to the chapter directory avoided a path-length problem in the Mathlib build.

The remaining Chapter 1 modules and projects 2–35 were not rebuilt in this publication run. No project-wide `Audit.lean` runs or chapter-wide `Examples.lean` runs are claimed. The small executable models in chapters 1, 2, 8, 16, 31 and 35 illustrate the algorithms with the dependencies available in Verso. Other opening checks can be arithmetic or list identities. The project excerpts use the original files, with their imports and context available in the atlas.

## How much is explained

The guide includes 35 walkthroughs and 105 exercises. The offline reader places **111 statements and proofs** and **54 specifications** above the corresponding Lean declarations. These counts include the featured results. All explicit definitions, abbreviations, lemmas and theorems in the six modules below have notes.

| Chapter | Module |
| --- | --- |
| 1 | `Role/Algorithms.lean` |
| 2 | `GettingStarted/Insertion.lean` |
| 15 | `DynamicProgramming/Rod.lean` |
| 16 | `Greedy/Activity.lean` |
| 26 | `MaximumFlow/Network.lean` |
| 35 | `ApproximationAlgorithms/VertexCover.lean` |

The index finds 8,910 written theorem or lemma declarations and 5,043 definitions or abbreviations across the atlas. Many serve as auxiliary facts or data descriptions. A full editorial explanation for each declaration remains open. Formal checks of the displayed Lean code do not establish the correctness of the English prose or hand traces.

## Published file hashes

| File | SHA-256 |
| --- | --- |
| [Study guide](StudyGuide.pdf) | `b751abca39ae741f0c78cd7a5a3d381e7b8d74c002210da3c2a28fd0767fb518` |
| [Source atlas](Algorithms.pdf) | `3fde1102bed3c26b6dbb7e53a03742638e64dabb5948d705cb77551fcdd07bea` |
| [Portable reader](../docs/index.html) | `c0c8a58c94e3fc368916167a104390a37b76134c0216198b87f5484a0f58180a` |
| [Inventory](coverage.json) | `f65485a4a56488117e38f55a9e8ca5b42d6ebd0794cf91f4bb364d8e38d8f911` |

The PDFs use deterministic internal timestamps. Their covers give the edition date. Use the semantic HTML reader for reflowable text, heading navigation and tables. The PDFs are untagged.

Cite AItoBit, *Functional Data Structures and Algorithms in Lean 4*, study edition, 29 December 2026, chapter and theorem. [Report an erratum](https://github.com/AItoBit/functional-data-structures-and-algorithms/issues) with a page number or reader link.
