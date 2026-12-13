import SpanningTrees.CutCharacterization

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

abbrev Internal (ends : E → V × V) (side : V → Prop) (e : E) : Prop :=
  side (ends e).1 ∧ side (ends e).2

def restrictEnds (ends : E → V × V) (side : V → Prop) :
    {e // Internal ends side e} → Subtype side × Subtype side :=
  fun e => (⟨(ends e.1).1,e.2.1⟩,⟨(ends e.1).2,e.2.2⟩)

omit [DecidableEq E] in
theorem reach_restrict_lift {ends : E → V × V} {side : V → Prop}
    {s : Finset {e // Internal ends side e}} {t : Finset E} {x y : Subtype side}
    (h : Reach (restrictEnds ends side) s x y)
    (sub : ∀ e ∈ s, e.val ∈ t) : Reach ends t x.val y.val := by
  obtain ⟨vs,h⟩ := h
  induction h with
  | nil x => exact Reach.refl _ _ _
  | @cons e x y ys z m j walk ih =>
    have ej : Joins ends e.val x.val y.val := by
      unfold Joins restrictEnds at j
      exact j.imp (congrArg (fun p : Subtype side × Subtype side => (p.1.val,p.2.val))) (congrArg (fun p : Subtype side × Subtype side => (p.1.val,p.2.val)))
    exact (Reach.edge (sub e m) ej).trans ih

/-- Exercise 23.1-9. A connected induced subtree of an optimum is optimal
on the restricted vertex and edge sets. -/
theorem optimal_induced {ends : E → V × V} {w : E → ℤ} {G t : Finset E}
    (opt : Optimal ends w G t) (side : V → Prop) [DecidablePred side]
    (conn : Connected (restrictEnds ends side) (t.subtype (Internal ends side))) :
    Optimal (restrictEnds ends side) (fun e => w e.val)
      (G.subtype (Internal ends side)) (t.subtype (Internal ends side)) := by
  let T := t.subtype (Internal ends side)
  let G' := G.subtype (Internal ends side)
  have sub : T ⊆ G' := Finset.subtype_mono opt.1
  have lift {f : {e // Internal ends side e}} {x y : Subtype side}
      (h : Reach (restrictEnds ends side) (T.erase f) x y) :
      Reach ends (t.erase f.val) x.val y.val := by
    apply reach_restrict_lift h
    intro e mem
    obtain ⟨ne,em⟩ := Finset.mem_erase.mp mem
    exact Finset.mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),Finset.mem_subtype.mp em⟩
  have tree : Tree (restrictEnds ends side) T := by
    refine ⟨conn,?_⟩
    intro f fm c
    exact tree_edge_bridge opt.2.1 (Finset.mem_subtype.mp fm)
      (lift (c (restrictEnds ends side f).1 (restrictEnds ends side f).2))
  refine (optimal_iff_fundamental_light sub tree).mpr ?_
  intro f fm
  have ft : f.val ∈ t := Finset.mem_subtype.mp fm
  have eq (x : Subtype side) :
      Fundamental (restrictEnds ends side) T f x ↔ Fundamental ends t f.val x.val := by
    constructor
    · exact lift
    · intro h
      rcases fundamental_sides tree fm x with l|r
      · exact l
      · exact (tree_edge_bridge opt.2.1 ft (h.symm.trans (lift r))).elim
  have global := optimal_edge_light opt ft
  refine ⟨sub fm,fundamental_cross tree fm,?_⟩
  intro e eg cross
  apply global.2.2 e.val (Finset.mem_subtype.mp eg)
  unfold Crosses at cross ⊢
  rcases cross with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨(eq _).mp a,fun h => b ((eq _).mpr h)⟩
  · exact .inr ⟨fun h => a ((eq _).mpr h),(eq _).mp b⟩

end CLRS.SpanningTrees
