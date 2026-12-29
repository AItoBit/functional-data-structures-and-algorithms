import VersoManual
import Book.Ch01
import Book.Ch02
import Book.Ch03
import Book.Ch04
import Book.Ch05
import Book.Ch06
import Book.Ch07
import Book.Ch08
import Book.Ch09
import Book.Ch10
import Book.Ch11
import Book.Ch12
import Book.Ch13
import Book.Ch14
import Book.Ch15
import Book.Ch16
import Book.Ch17
import Book.Ch18
import Book.Ch19
import Book.Ch20
import Book.Ch21
import Book.Ch22
import Book.Ch23
import Book.Ch24
import Book.Ch25
import Book.Ch26
import Book.Ch27
import Book.Ch28
import Book.Ch29
import Book.Ch30
import Book.Ch31
import Book.Ch32
import Book.Ch33
import Book.Ch34
import Book.Ch35

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Functional Data Structures and Algorithms in Lean 4" =>
%%%
authors := ["AItoBit"]
%%%

A sorting routine can return a perfectly ordered list and still lose half its input. A search tree can have short paths and still send a lookup in the wrong direction. How do we write a claim strong enough to rule out the bug we care about?

The 35 chapters of this book contain all 1,026 Lean files from the [AItoBit formalization](https://github.com/AItoBit/functional-data-structures-and-algorithms) at [revision e5524e7](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420). Start with the worked example in a chapter, then follow its reading guide into the definitions, algorithms and proofs. Each file includes its imports and surrounding context.

Verso checks the introductory examples. Some test a calculation or a small model. The [study guide](https://github.com/AItoBit/functional-data-structures-and-algorithms/raw/refs/heads/main/book/StudyGuide.pdf) pairs each featured proof with its mathematical argument and the chapter’s coverage map. Use the original Lake project to check the full listings against Mathlib.

For a first pass, read chapters 1, 2 and 8 together. Each adds something to the meaning of sorting. For a second route, follow the witnesses of optimality in chapters 23, 26 and 29. A cut, a flow or a set of prices can settle a question without repeating the search.

*An accumulator that changes*

Suppose we move the head of a list onto a second list until the first list is empty. At the first call the second list is empty too. After one step it holds an element. A proof that talks only about the empty accumulator loses its induction hypothesis precisely when we need it.

```lean
def drain {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => drain xs (x :: acc)

theorem drain_spec {α : Type} (xs acc : List α) :
    drain xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [drain, ih, List.reverse_cons, List.append_assoc]

example : drain [1, 2, 3] [] = [3, 2, 1] := rfl
```

Read the equation in `drain_spec` from right to left. The old accumulator survives as a suffix. Moving `x` onto it before the recursive call has the same effect as appending `x` to the reversed tail and then joining the old suffix. Associativity is what makes these descriptions agree.

The phrase `generalizing acc` keeps that suffix arbitrary in the induction hypothesis. Chapter 1 uses the same move with a sorted accumulator. There, preserving its order creates an additional proof obligation at every step.

*Sources and editions*

The chapter sequence follows Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest and Clifford Stein, Introduction to Algorithms, third edition, MIT Press, 2009. The source collection covers the repository as published. Each project’s README records assumptions and open problems.

[Read the PDF](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/main/book/Algorithms.pdf) or [build the Verso edition](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/main/book). For background, see [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) and [Verso](https://github.com/leanprover/verso).

{include 1 Book.Ch01}

{include 1 Book.Ch02}

{include 1 Book.Ch03}

{include 1 Book.Ch04}

{include 1 Book.Ch05}

{include 1 Book.Ch06}

{include 1 Book.Ch07}

{include 1 Book.Ch08}

{include 1 Book.Ch09}

{include 1 Book.Ch10}

{include 1 Book.Ch11}

{include 1 Book.Ch12}

{include 1 Book.Ch13}

{include 1 Book.Ch14}

{include 1 Book.Ch15}

{include 1 Book.Ch16}

{include 1 Book.Ch17}

{include 1 Book.Ch18}

{include 1 Book.Ch19}

{include 1 Book.Ch20}

{include 1 Book.Ch21}

{include 1 Book.Ch22}

{include 1 Book.Ch23}

{include 1 Book.Ch24}

{include 1 Book.Ch25}

{include 1 Book.Ch26}

{include 1 Book.Ch27}

{include 1 Book.Ch28}

{include 1 Book.Ch29}

{include 1 Book.Ch30}

{include 1 Book.Ch31}

{include 1 Book.Ch32}

{include 1 Book.Ch33}

{include 1 Book.Ch34}

{include 1 Book.Ch35}
