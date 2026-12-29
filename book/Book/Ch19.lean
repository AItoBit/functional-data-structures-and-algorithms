import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Why Fibonacci numbers appear in heaps" =>
%%%
tag := "ch19"
%%%

[Fibonacci Heaps](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/19%20-%20Fibonacci%20Heaps)

A root in a Fibonacci heap has five children. What can we deduce about its descendants from the order in which those children arrived?

When two roots of equal degree are linked, one becomes the youngest child of the other. A nonroot can lose one child and remain attached. A second loss triggers a cut under the usual marking rule. So a child’s current degree tells us something about the degree its parent had at the moment of linking.

List the surviving children from oldest to youngest, starting at index zero. A child at index `i` had at least `i` older siblings when it arrived. Its own degree then matched the parent’s degree. Even after one loss it must have at least `i - 1` children, interpreting subtraction at zero as zero.

# Counting below a root of degree five

The five children have minimum degrees 0, 0, 1, 2 and 3. A child with degree zero contributes at least itself. One with degree one contributes at least two nodes. One with degree two needs itself and two children, giving three. Degree three needs itself and subtrees of at least one, one and two nodes, giving five.

The original root therefore accounts for at least 1 + 1 + 1 + 2 + 3 + 5 nodes. That total is 13, the seventh Fibonacci number when the sequence starts at zero. Here the seven in the index is the degree plus two. We can see why by adding the child contributions in order.

```lean
example : 1 + [1, 1, 2, 3, 5].sum = 13 := by decide
```

# Read the history one edge at a time

[`fib_size`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/19%20-%20Fibonacci%20Heaps/FibHeap/Degree.lean#L98)

```
theorem fib_size (s : Shape) (v : Valid 2 s) : Nat.fib (s.degree+2) ≤ s.size
```

The premise `Valid 2 s` gives linkage evidence at each edge and the same invariant for each child. The local lemma `child_degree` gives `i + 1 ≤ d + 2` for current child degree `d`. The inductive bound on that child is at least the Fibonacci number at index `d + 2`.

Monotonicity lets us use the smaller index `i + 1` for every child. A summation lemma combines those bounds, with one additional node for the root. This proves the lower size bound at index two beyond the root degree. Exponential growth of the Fibonacci numbers then limits degree logarithmically.

This result assumes the linkage invariant. Its preservation across every executable heap update remains open in the chapter. Even trees of small degree may have linear height.

# Practice

Could a valid subtree with 20 nodes have degree six?

*Solution.* No. The next child must contribute at least eight nodes. The lower bound becomes 13 + 8 = 21.
