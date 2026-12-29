import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A safe edge across a cut" =>
%%%
tag := "ch23"
%%%

[Minimum Spanning Trees](https://github.com/AItoBit/functional-data-structures-and-algorithms/tree/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/23%20-%20Minimum%20Spanning%20Trees)

Two equally cheap edges connect opposite sides of a network. Can either be chosen without giving up an optimal spanning tree?

Suppose the edges selected so far all belong to some minimum spanning tree. The algorithm need not know which tree witnesses this fact. Draw a cut by assigning each vertex to one of two sides. A cut respects the selection if no selected edge crosses it. A light edge has minimum weight among the graph edges that do cross.

Safety means that at least one minimum spanning tree contains the enlarged selection. That wording matters when weights tie. Different choices can require different witnesses. The proof can change the witnessing tree along the way as long as every earlier commitment survives.

# Two ways to connect four towns

Four towns A, B, C and D have roads AB and CD costing one each, AC and BC costing three each, and BD costing five. Choose AB and CD. The cut separating A and B from C and D respects both selections. The cheapest crossing roads are AC and BC.

A spanning tree on four towns uses three roads. The two cheapest roads together cost two and every connection across the cut costs at least three. The tree with AB, CD and AC attains five. If we prefer BC instead, remove AC from that tree and insert BC. The new tree retains both selected roads for the same total.

```lean
example : 1 + 1 + min 3 (min 3 5) = 5 ∧
    5 - 3 + 3 = 5 := by decide
```

# Find a removable edge on the path

[`safe_cut`](https://github.com/AItoBit/functional-data-structures-and-algorithms/blob/e5524e72ac9570e4d6be70cb91c6598af8ccc420/chapters/23%20-%20Minimum%20Spanning%20Trees/SpanningTrees/Cut.lean#L75)

```
theorem safe_cut {ends : E → V × V} {w : E → ℤ}
      {G A T : Finset E} {side : V → Prop}
    {e : E} (opt : Optimal ends w G T) (part : A ⊆ T)
    (respect : Respects ends side A) (light : Light ends w G side e) :
    Safe ends w G A e
```

Start with the optimal tree supplied in the hypotheses. If it contains the proposed edge, it already witnesses safety. Otherwise the tree path between the proposed endpoints must cross the cut. The lemma `cut_exchange` finds a crossing edge on that path whose removal allows insertion of the proposed edge while preserving the tree property.

Since the cut respects the selected set, the removed edge cannot be a prior choice. Lightness bounds the inserted weight by the removed weight. The new total is therefore no larger than the old optimum, so it is at most the weight of every competing tree. This supplies the required new witness.

The theorem assumes a partial selection already contained in an optimum. A cheap crossing edge cannot repair an earlier choice that rules out every optimum.

# Practice

Suppose BC now costs four. Can any optimum still contain BC?

*Solution.* No. Even pairing BC with the two cheapest other roads costs six. The tree using AC still costs five.
