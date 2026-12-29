# Functional Data Structures and Algorithms in Lean 4

[Read the PDF](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/main/book/Algorithms.pdf) · [Verso manuscript](Book.lean) · [Chapter sources](Book/) · [Lean projects](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/main/chapters)

Each of the 35 chapters follows a worked example into one of the repository's proofs. The introduction develops an accumulator invariant by induction. Every chapter ends with a question and a worked solution. The PDF has a linked table of contents, bookmarks and links back to the code.

## Build the book

Use Git and [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.19.0 toolchain. From the directory containing this README, run

```sh
lake build Book
lake env lean --run Main.lean
```

The first command checks the manuscript, including its Lean examples. The second runs Verso and writes both `_out/html-single/index.html` and `_out/book.json`. Keep the HTML file with its accompanying assets. Add `--with-html-multi` to the second command for a site with one page per chapter.

## Reproduce the portable editions

With Python 3.12 in a virtual environment, run these commands after the Verso build.

```sh
python -m pip install -r requirements.txt
python edition.py
```

The renderer reads the document tree exported by Verso. It writes `_out/Algorithms.pdf` and a self-contained `_out/index.html` with collapsible solutions. The PDF uses ReportLab with DejaVu and STIX fonts from Matplotlib. For a release, copy the PDF into this directory and the portable HTML into `docs/index.html` at the repository root. Copy the contents of `_out/html-single/` into `docs/verso/`, retaining the license notices in `NOTICE.txt`.

## Edit and verify a chapter

Edit the corresponding module in `Book/`. Each chapter contains its topic link, opening question, two introductory paragraphs, a worked example, a proof discussion and a practice section. The renderer checks this structure so that chapter spreads stay synchronized. Update the pinned links and excerpts together if the referenced formalization changes.

Fenced `lean` examples are elaborated by Verso. The second listing in each chapter reproduces a theorem statement in its original context, with line wrapping adjusted. To inspect its proof, follow the source link to [the chapter revision](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters) and build that project's Lake targets. The manuscript is a separate Lake package. Building it does not rebuild the 35 Mathlib projects.

The chapter order follows Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, third edition, MIT Press, 2009. This book is a companion to the AItoBit formalization.
