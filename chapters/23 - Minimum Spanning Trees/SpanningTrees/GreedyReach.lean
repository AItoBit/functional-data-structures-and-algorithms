import SpanningTrees.Exchange
import SpanningTrees.GreedyData

namespace CLRS.SpanningTrees

section Reach
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.congr {ends : E → V × V} {e : E} {x y : V}
    (j : Joins ends e x y) (f : V → α) :
    f x = f y ↔ f (ends e).1 = f (ends e).2 := by
  rcases j with h|h
  · rw [h]
  · rw [h]
    exact eq_comm

omit [DecidableEq V] [DecidableEq E] in
theorem Walk.eq_of_edges {ends : E → V × V} {s : Finset E} {x y : V} {vs : List V}
    (walk : Walk ends s x vs y) (f : V → α)
    (internal : ∀ e ∈ s, f (ends e).1 = f (ends e).2) : f x = f y := by
  induction walk with
  | nil => rfl
  | cons m j _ ih => exact ((j.congr f).mpr (internal _ m)).trans ih

omit [DecidableEq V] [DecidableEq E] in
theorem joins_ends (ends : E → V × V) (e : E) :
    Joins ends e (ends e).1 (ends e).2 := Or.inl (Prod.eta _).symm

def LabelsCorrect (ends : E → V × V) (s : KruskalState V E) : Prop :=
  ∀ x y, s.labels x = s.labels y ↔ Reach ends s.selected x y

omit [DecidableEq V] in
theorem labels_start (ends : E → V × V) : LabelsCorrect ends KruskalState.start := by
  intro x y
  change x = y ↔ Reach ends ∅ x y
  constructor
  · rintro rfl
    exact Reach.refl _ _ _
  · rintro ⟨xs,walk⟩
    cases walk with
    | nil => rfl
    | cons h => simp at h

theorem labels_insert (ends : E → V × V) (s : KruskalState V E) (e : E)
    (h : LabelsCorrect ends s) :
    LabelsCorrect ends
      ⟨mergeLabels s.labels (ends e).1 (ends e).2, insert e s.selected⟩ := by
  intro a b
  simp only
  rw [mergeLabels_eq]
  constructor
  · intro hm
    have old {x y : V} (hr : s.labels x = s.labels y) :
        Reach ends (insert e s.selected) x y := ((h x y).mp hr).mono (Finset.subset_insert _ _)
    have step := Reach.edge (Finset.mem_insert_self e s.selected) (joins_ends ends e)
    rcases hm with heq|⟨ha,hb⟩|⟨ha,hb⟩
    · exact old heq
    · exact (old ha).trans (step.trans ((old hb).symm))
    · exact (old ha).trans (step.symm.trans ((old hb).symm))
  · intro hr
    apply (mergeLabels_eq _ _ _ a b).mp
    obtain ⟨vs,walk⟩ := hr
    apply walk.eq_of_edges
    intro f fm
    apply (mergeLabels_eq _ _ _ _ _).mpr
    rcases Finset.mem_insert.mp fm with feq|fm
    · subst f
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl ((h _ _).mpr (Reach.edge fm (joins_ends ends f)))

theorem labels_step (ends : E → V × V) (s : KruskalState V E) (e : E)
    (h : LabelsCorrect ends s) : LabelsCorrect ends (kruskalStep ends s e) := by
  show LabelsCorrect ends (if s.labels (ends e).1 = s.labels (ends e).2 then s else _)
  split
  · exact h
  · exact labels_insert ends s e h

theorem kruskalStep_preserves (ends : E → V × V) (s : KruskalState V E) (e : E) :
    s.selected ⊆ (kruskalStep ends s e).selected := by
  change s.selected ⊆ (if s.labels (ends e).1 = s.labels (ends e).2 then s else _).selected
  split
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _

theorem kruskalStep_joins (ends : E → V × V) (s : KruskalState V E) (e : E)
    (h : LabelsCorrect ends s) :
    Reach ends (kruskalStep ends s e).selected (ends e).1 (ends e).2 := by
  change Reach ends (if s.labels (ends e).1 = s.labels (ends e).2 then s else _).selected _ _
  split
  · exact (h _ _).mp ‹_›
  · exact Reach.edge (Finset.mem_insert_self _ _) (joins_ends ends e)

theorem kruskalScan_correctReach (ends : E → V × V) (edges : List E) (s : KruskalState V E)
    (h : LabelsCorrect ends s) :
    LabelsCorrect ends (kruskalScan ends edges s) ∧
      s.selected ⊆ (kruskalScan ends edges s).selected ∧
      ∀ e ∈ edges, Reach ends (kruskalScan ends edges s).selected (ends e).1 (ends e).2 := by
  induction edges generalizing s with
  | nil => exact ⟨h,Finset.Subset.rfl,by simp⟩
  | cons e edges ih =>
    have h' := ih _ (labels_step ends s e h)
    refine ⟨h'.1,(kruskalStep_preserves ends s e).trans h'.2.1,?_⟩
    intro f fm
    rcases List.mem_cons.mp fm with he|hf
    · subst f
      exact (kruskalStep_joins ends s e h).mono h'.2.1
    · exact h'.2.2 _ hf

theorem kruskal_connected (ends : E → V × V) (w : E → ℤ) (edges : List E)
    (hc : Connected ends edges.toFinset) : Connected ends (kruskal ends w edges) := by
  intro x y
  apply (hc x y).replace
  intro e h
  have he : e ∈ edges := List.mem_toFinset.mp h
  exact (kruskalScan_correctReach ends _ KruskalState.start (labels_start ends)).2.2 e
    ((sortedEdges_perm w edges).symm.subset he)

end Reach
end CLRS.SpanningTrees
