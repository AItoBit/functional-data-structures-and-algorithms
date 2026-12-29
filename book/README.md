# Functional Data Structures and Algorithms in Lean 4

[Search the book](https://aitobit.github.io/functional-data-structures-and-algorithms/) · [Read the Verso edition](https://aitobit.github.io/functional-data-structures-and-algorithms/verso/) · [Download the PDF](https://github.com/AItoBit/functional-data-structures-and-algorithms/raw/refs/heads/main/book/Algorithms.pdf) · [Coverage by file](coverage.json)

The expanded edition includes all **1,026 Lean files** in the 35 chapter projects at [revision e5524e7](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters). Each chapter opens with a worked example and an exercise with a solution. A reading guide then connects the algorithms, invariants and proof techniques in that chapter. The source collection includes imports, definitions, implementations, theorem statements, full proof terms and tactics, examples and audit scripts.

## Find an implementation or proof

In the [searchable reader](https://aitobit.github.io/functional-data-structures-and-algorithms/), press `/` or use **Search** to find a file or declaration. Filter by chapter or declaration type. A result opens the module and highlights the relevant line. Click its line number to get a permanent link within this edition. **Copy file** copies the source without line numbers. Download [the standalone HTML](https://github.com/AItoBit/functional-data-structures-and-algorithms/raw/refs/heads/main/docs/index.html) to use this reader offline.

The [native Verso book](https://aitobit.github.io/functional-data-structures-and-algorithms/verso/) has a module index in each chapter. In the 3,509-page PDF, the first two chapter pages link directly to the module index and the featured theorem’s full proof. The PDF sidebar lists the 35 chapters and all their files. A continuation arrow marks a wrapped source line. The source link in the top right opens the original file at the first line on that page.

## Rebuild

Keep `book/` beside `chapters/` in the repository. Install Git and [Elan](https://github.com/leanprover/elan). In `book/`, use the pinned Lean 4.19.0 toolchain and the dependency revisions in `lake-manifest.json`.

```sh
lake build Book
lake env lean --run Main.lean
```

The first command builds the explanatory chapters and checks their inline Lean examples. The second uses [Main.lean](Main.lean) to assemble a Verso manual with every source file as a verbatim code block. The files remain in the original project trees, so scripts and chapter-specific imports do not run during typesetting. Verso writes `_out/html-single/index.html` with its assets and exports the same document tree as `_out/book.json`.

In a Python 3.12 virtual environment, render the portable editions.

```sh
python -m pip install -r requirements.txt
python edition.py
```

The renderer checks every exported listing against the corresponding Lean file after normalizing line endings. It stops on a missing, duplicated or changed file. It writes `_out/Algorithms.pdf`, `_out/index.html` and `_out/coverage.json`. The coverage report records file hashes, source lines, PDF page ranges and the number of explicit `def`, `abbrev`, `theorem` and `lemma` declarations found by the search index. These counts describe written declarations, not independent verification results.

For a separate publication check, install `lxml` and `pymupdf`, then run `python check_edition.py`. This compares the complete HTML listings to the files, compares non-whitespace characters in every PDF listing with the corresponding source, and checks bookmarks, internal destinations and source URLs.

## Edit or verify the source

Edit [Book.lean](Book.lean) and [Book/](Book/) for the introductory text, [chapters.json](chapters.json) for reading guides and the corresponding chapter project for an implementation or proof. The catalogue orders modules by local import dependencies. Run `python library.py` before the build to refresh its file list if paths change. Update the source revision and links together when adopting a new snapshot.

To check a full proof with its actual dependencies, follow the build instructions in that chapter's README. Each chapter is its own Lake project and some import siblings. The Verso build checks the examples in the explanatory text. It does not rebuild the 35 Mathlib projects or resolve open questions documented in their READMEs.

For publication, copy the PDF and coverage report to `book/`, the portable reader to `docs/index.html`, and the contents of `_out/html-single/` to `docs/verso/`. Retain `docs/verso/NOTICE.txt`. The PDF uses ReportLab with DejaVu and STIX fonts distributed with Matplotlib.

The chapter order follows Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest and Clifford Stein, *Introduction to Algorithms*, third edition, MIT Press, 2009. This book documents the AItoBit Lean formalization.
