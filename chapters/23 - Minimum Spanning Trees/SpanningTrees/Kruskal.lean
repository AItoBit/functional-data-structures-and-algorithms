import SpanningTrees.CutOptimal
import SpanningTrees.GreedyChoices

namespace CLRS.SpanningTrees

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem kruskalScan_safe (ends : E → V × V) (w : E → ℤ) (G : Finset E)
    (edges : List E) (s : KruskalState V E)
    (hl : LabelsCorrect ends s)
    (sorted : edges.Pairwise (fun a b => w a ≤ w b))
    (inG : ∀ e ∈ edges, e ∈ G)
    (cover : ∀ e ∈ G, e ∈ edges ∨ Reach ends s.selected (ends e).1 (ends e).2)
    (optimal : ∃ T, Optimal ends w G T ∧ s.selected ⊆ T) :
    ∃ T, Optimal ends w G T ∧ (kruskalScan ends edges s).selected ⊆ T := by
  induction edges generalizing s with
  | nil => exact optimal
  | cons e edges ih =>
    let s' := kruskalStep ends s e
    have hc : ∀ f ∈ G, f ∈ edges ∨ Reach ends s'.selected (ends f).1 (ends f).2 := by
      intro f hf
      rcases cover f hf with fm|hr
      · rcases List.mem_cons.mp fm with fe|fm
        · subst f
          exact Or.inr (kruskalStep_joins ends s e hl)
        · exact Or.inl fm
      · exact Or.inr (hr.mono (kruskalStep_preserves ends s e))
    apply ih s' (labels_step ends s e hl) sorted.tail (fun f hf => inG f (List.mem_cons_of_mem _ hf)) hc
    obtain ⟨T,ht,hs⟩ := optimal
    by_cases h : s.labels (ends e).1 = s.labels (ends e).2
    · exact ⟨T,ht,by simpa [s',kruskalStep,h] using hs⟩
    · let side : V → Prop := fun v => s.labels v = s.labels (ends e).1
      have respects : Respects ends side s.selected := by
        intro f hf hf'
        have heq := (hl _ _).mpr (Reach.edge hf (joins_ends ends f))
        exact hf'.elim (fun ⟨a,b⟩ => b (heq.symm.trans a)) (fun ⟨a,b⟩ => a (heq.trans b))
      have light : Light ends w G side e := by
        refine ⟨inG e (by simp), Or.inl ⟨rfl,Ne.symm h⟩, ?_⟩
        intro f fg crosses
        rcases cover f fg with hm|hr
        · rcases List.mem_cons.mp hm with rfl|hm
          · exact le_rfl
          · exact (List.pairwise_cons.mp sorted).1 f hm
        · have eq := (hl _ _).mpr hr
          exact crosses.elim
            (fun ⟨a,b⟩ => (b (eq.symm.trans a)).elim) (fun ⟨a,b⟩ => (a (eq.trans b)).elim)
      obtain ⟨U,hu,hsub⟩ := safe_cut ht hs respects light
      exact ⟨U,hu,by simpa [s',kruskalStep,h] using hsub⟩

/-- Sorted-edge Kruskal returns a minimum spanning tree whenever one exists
for the input graph. Graphs with parallel edge identities or negative
integer weights are included. -/
theorem kruskal_optimal_of_exists (ends : E → V × V) (w : E → ℤ) (edges : List E)
    (exists_optimal : ∃ T, Optimal ends w edges.toFinset T) :
    Optimal ends w edges.toFinset (kruskal ends w edges) := by
  obtain ⟨T,ht⟩ := exists_optimal
  have hc := kruskal_connected ends w edges (fun x y => (ht.2.1.1 x y).mono ht.1)
  let sorted := sortedEdges w edges
  obtain ⟨T',ht',hsub⟩ := kruskalScan_safe ends w edges.toFinset sorted KruskalState.start
    (labels_start ends) (sortedEdges_sorted w edges)
    (fun e he => List.mem_toFinset.mpr ((sortedEdges_perm w edges).subset he))
    (fun e he => Or.inl ((sortedEdges_perm w edges).symm.subset (List.mem_toFinset.mp he)))
    ⟨T,ht,Finset.empty_subset _⟩
  change kruskal ends w edges ⊆ T' at hsub
  exact (tree_subset_eq ht'.2.1 hc hsub).symm ▸ ht'

theorem kruskal_optimal (ends : E → V × V) (w : E → ℤ) (edges : List E)
    (connected : Connected ends edges.toFinset) :
    Optimal ends w edges.toFinset (kruskal ends w edges) :=
  kruskal_optimal_of_exists ends w edges (optimal_exists connected)

end CLRS.SpanningTrees
