# Part 0 · How to read the mathematics

A routine promises to sort a list. Would you accept a function that always returns the empty list? Keep that question in mind as you read the next three lines.

| Input | Proposed answer | What the test detects |
| --- | --- | --- |
| [3, 1, 3] | [1, 3] | Ordered, but one occurrence is missing. |
| [3, 1, 3] | [3, 3, 1] | All entries survive, but the last pair is out of order. |
| [3a, 1, 3b] | [1, 3b, 3a] | Ordered by key and a permutation, but the equal keys traded places. |

The first two tests suggest a **specification**, a relation S between an input x and an acceptable answer y. For a function f, correctness means that S(x, f(x)) holds for each allowed x. A precondition restricts those inputs. If the procedure may fail or exhaust fuel, ask separately whether it succeeds and what follows on success. The third test adds **stability**. To state it, retain each record's identity even when two keys compare equal.

## Reading routes

Read chapters 1 and 2 for the sorting contract, then 8 for stability and 9 for ranks. Try 3 and 4 before comparing recurrences. For mutable-looking structures built from immutable values, follow 10, 12, 13, 14 and 17. For graphs, start with 22 and take 23, 26 and 29 together to compare certificates of optimality. For approximation, follow 34 with 35. These are reading suggestions. Each chapter's coverage map names the sibling projects that Lake actually needs.

## Types, functions and evidence

Read `f : A → B` as a function accepting an A and returning a B. Application associates to the left, so `f x y` means `(f x) y`. An expression such as `fun n => n + 1` describes a function without giving it a name. A pair `p : A × B` has projections `p.1` and `p.2`. A relation `R : A → B → Prop` returns a proposition. The declaration `h : R x y` supplies evidence for that proposition.

| Symbol or form | Reading |
| --- | --- |
| ∀ x, P x | For every x the claim holds. To prove it, choose an arbitrary x. |
| ∃ x, P x | Some witness works. Give a witness and justify its property. |
| P ∧ Q · P ∨ Q | Prove both claims, or exhibit one of the alternatives, respectively. |
| P → Q · P ↔ Q | Implication needs a derivation of Q assuming P. Equivalence needs both directions. |
| ¬P · x ≠ y | P implies a contradiction. Inequality denies equality. |
| (x : α) · {x : α} | Supply an explicit argument, or let Lean infer an implicit one from context. |
| [LinearOrder α] | Type class search supplies a total order, its laws and decision procedures. |
| Type u · Type* | A universe level, named or inferred. It lets one proof serve many types. |

A `Bool` is a data value. A proposition such as `x = y` needs a proof. With `[DecidableEq α]`, Lean can test equality of two elements and `decide (x = y)` returns a Boolean. The tactic `decide` can close concrete decidable propositions by computation. A displayed calculation may check just one intermediate identity. A theorem with a variable input says more.

## Containers and boundary cases

| Notation | Meaning and a useful test |
| --- | --- |
| List α · [] · x :: xs | A finite sequence, the empty sequence, or one element followed by a tail. The operation ++ concatenates. |
| xs.Perm ys | Same elements with the same multiplicities. For example, [1,1] fails this test against [1]. |
| xs.Sublist ys | Delete zero or more entries from ys without changing the order of the survivors. |
| xs.Pairwise R | R holds between each earlier element and each later one. This is automatic for lists of length zero or one. |
| Array α · xs[i]? | An indexed sequence. Optional lookup returns none outside the valid range. |
| Fin n · Finset α · Fintype α | A number less than n, a finite set without duplicates, and a way to enumerate all elements of a finite type. |
| Option α · Sum α β | Option offers none or some value. Sum offers a left value or a right value. In chapter 1 the two branches continue and finish. |

Read each index against its own representation. A zero-based rank i is the (i + 1)st entry. The half-open interval [l, h) includes l and excludes h, so adjacent intervals meet without sharing an element. Chapter 6 uses positions 1 through n for its heap. Chapter 10 reserves a ring slot to distinguish full from empty. Chapter 32 distinguishes the position after a match from its starting offset. In a tree, first check whether height counts edges, internal nodes or black nodes.

## Induction, termination and fuel

To prove something about every list, prove it for [] and then for x :: xs assuming the claim for xs. If a recursive call changes an accumulator, quantify over the accumulator **before** applying the induction hypothesis. For instance, reversing [a,b] onto [c] first moves a, leaving the smaller problem of reversing [b] onto [a,c]. A hypothesis restricted to [c] cannot handle that call. The general result is the reversed input followed by the original suffix.

When the recursive argument is a subinterval rather than a literal tail, choose a measure such as h − l. A `termination_by` clause names it and `decreasing_by` provides the decrease proof. Well-founded induction then makes the claim available on every smaller instance. Fuel instead makes the interpreter total by stopping after a bounded number of transitions. A transition may traverse a long list.

## Numbers, cost and growth

The naturals ℕ start at zero and truncate subtraction, so 2 − 5 gives 0 there. In ℤ the answer is −3. Division of naturals discards a remainder. The real numbers ℝ support exact mathematical analysis. A field allows division by a nonzero scalar. An ordered ring connects arithmetic and order, for instance through monotonicity of multiplication by a positive value. Check the type before cancelling a factor or moving a term.

Suppose a run performs n comparisons and copies a list of length n at each comparison. Counting comparisons alone hides the quadratic copying work. Name the input size, the primitive operation and the quantifier over inputs. Worst case takes a maximum at fixed size, average case uses a distribution, and an amortized bound controls the total across a sequence without any distribution.

| Growth for eventually nonnegative f, g | Requirement beyond some threshold |
| --- | --- |
| f = O(g) | For some C > 0, f(n) ≤ C g(n). |
| f = Ω(g) | For some c > 0, c g(n) ≤ f(n). |
| f = Θ(g) | Both bounds hold, possibly with different constants. |
| f = o(g) | For every ε > 0, eventually f(n) ≤ ε g(n). |
| f = ω(g) | For every C > 0, eventually C g(n) ≤ f(n). |

In Lean, `∀ᶠ n in atTop` means that the claim holds for every n past a threshold. The threshold can depend on a constant chosen earlier. For 3n + 2 ≤ 5n, n ≥ 1 suffices. Mathlib also uses bounds on norms. Chapter 3 explains where signs matter when comparing those bounds to nonnegative functions.

## Uniform choices and indicators

A uniform experiment gives each outcome of a finite nonempty set the same weight. The probability of an event is the fraction of outcomes it contains. Expectation is the weighted sum of a quantity over those outcomes. An indicator pays 1 on the event and 0 elsewhere, so its expectation equals the probability. Adding the indicators counts occurrences. Interchanging two finite sums proves linearity of expectation without requiring independence.

For three distinct ranks, the orders 123, 132, 213, 231, 312 and 321 give 3, 2, 2, 2, 1 and 1 records respectively when a record beats all earlier ranks. The mean is 11/6. The same answer comes from adding 1, 1/2 and 1/3. A deterministic routine driven by an arbitrary tape of choices needs a separate argument before such averages apply.

## Graphs, matrices and certificates

A directed edge (u,v) permits a step from u to v. A walk is a sequence of such steps and its length counts edges. A path without repeated vertices is simple. The sum of edge weights may differ from the length. A cut partitions the vertices into a set and its complement. In a network, summing flow conservation over the source side cancels internal flows. The remaining net outward flow cannot exceed the sum of the forward capacities. A feasible flow attaining this bound certifies its own optimality.

Read `Matrix m n K` as a table with row indices in m, column indices in n and entries in K. Transposition swaps the indices. The product A times x takes the dot product of each row with x. A dot product sums coordinatewise products. An identity about exact entries does not estimate numerical roundoff. For least squares, distinguish an optimal residual from uniqueness of the vector attaining it.

A witness certifies a yes answer. A reduction translates instances while preserving the answer in both directions. To claim a polynomial-time reduction, one also needs bounds in the chosen encoding and a cost model for computing the translation. Chapter 34 makes this distinction concrete.

## Reading a Lean proof

| Construct | Role in the argument |
| --- | --- |
| def · abbrev · noncomputable | Introduce a definition or transparent abbreviation. A noncomputable definition can depend on existence without providing executable code. |
| namespace · private · import | Qualify names, restrict a declaration's visibility or load another module. |
| intro · obtain · refine | Introduce a hypothesis, unpack evidence or give a partial term with remaining goals. |
| rfl · exact · apply | Close an identity by definition, supply a complete proof or reduce the goal to a lemma's premises. |
| rw · simp · simpa | Rewrite using an equality, simplify repeatedly or simplify a supplied result to the target. |
| cases · induction · generalizing | Split into constructors, add hypotheses for smaller cases or keep changing arguments arbitrary. |
| omega · linarith · nlinarith | Solve integer or natural linear constraints, combine linear inequalities or use additional polynomial consequences. |
| ring · field_simp | Normalize polynomial identities or clear denominators, with nonzero conditions where needed. |

## What Lean checks

The book uses Lean 4.19.0, Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` in the chapter projects and Verso revision `1cd32e2f2a8d4bf66b53ded8f61ff33916553f0c` in the manual. The source snapshot is `e5524e72ac9570e4d6be70cb91c6598af8ccc420`. Coverage of CLRS, third edition, is selective. The 35 detailed walkthroughs each follow one featured result.

From the repository's book directory, run `lake build Book` and `lake env lean --run Main.lean`. Verso elaborates the introductory examples and exports the listings as text. The publication scripts compare the listings with the source files. Neither step recompiles the 35 independent projects. The handwritten explanations and traces are editorial material.

To check a result, keep the chapter directories together. In the chosen project, run `lake exe cache get` then `lake build`. Where present, run `lake env lean Audit.lean` to inspect dependencies and `lake env lean Examples.lean` to elaborate examples. Use `--run` before the filename when it declares a main program whose output you want. The audits allow propext, Classical.choice and Quot.sound. Reading an audit script gives no evidence of a successful run. The coverage maps below describe the scope reported by each project. See the edition report for the checks actually performed.

Cite AItoBit, *Functional Data Structures and Algorithms in Lean 4*, study edition, 29 December 2026, chapter and theorem name. Include the source revision above when referring to a listing. Report errata through the repository's Issues tab with the chapter, declaration and smallest example that exhibits the problem.
