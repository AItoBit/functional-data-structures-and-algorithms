import SpanningTrees.CutExercises
import SpanningTrees.Kruskal

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

/-- Every old graph edge has a path in its MST using only edges no heavier
than itself. The proof uses the crossing edge on the simple tree path. -/
theorem optimal_threshold_path {ends : E → V × V} {w : E → ℤ} {G t : Finset E}
    (opt : Optimal ends w G t) {e : E} (eg : e ∈ G) :
    Reach ends (t.filter fun f => w f ≤ w e) (ends e).1 (ends e).2 := by
  classical
  by_cases inT : e ∈ t
  · exact Reach.edge (Finset.mem_filter.mpr ⟨inT,le_rfl⟩) (.inl (Prod.eta _).symm)
  · by_contra nf
    let side := Reach ends (t.filter fun f => w f ≤ w e) (ends e).1
    obtain ⟨vs,p,nd⟩ := (opt.2.1.1 (ends e).1 (ends e).2).simple
    obtain ⟨f,ft,a,b,j,sa,sb,_,_,left,right⟩ :=
      walk_cross (side:=side) p nd (Reach.refl _ _ _) nf
    have heavy : w e < w f := by
      by_contra! h
      exact sb (sa.trans (Reach.edge (Finset.mem_filter.mpr ⟨ft,h⟩) j))
    have nt := swap_tree opt.2.1 ft inT (.inl (Prod.eta _).symm) j left right
    have sub : insert e (t.erase f) ⊆ G :=
      Finset.insert_subset_iff.mpr ⟨eg,(Finset.erase_subset _ _).trans opt.1⟩
    have candidate := opt.2.2 _ sub nt
    rw [weight_swap ft inT] at candidate
    omega

/-- An edge set retaining a no-heavier replacement path for every discarded
edge has the same optimum spanning-tree weight as the full graph. -/
theorem sparse_preserves_optimum {ends : E → V × V} {w : E → ℤ} {G H t : Finset E}
    (sub : H ⊆ G)
    (replace : ∀ e ∈ G, e ∉ H →
      Reach ends (H.filter fun f => w f ≤ w e) (ends e).1 (ends e).2)
    (opt : Optimal ends w H t) : Optimal ends w G t := by
  classical
  by_cases done : G ⊆ H
  · rwa [Finset.Subset.antisymm done sub]
  · have exists_edge : ∃ e ∈ G, e ∉ H := by
      by_contra! none
      exact done none
    obtain ⟨e,eg,eh⟩ := exists_edge
    have hs : H ⊆ G.erase e := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => eh (h ▸ ha),sub ha⟩
    have p : Reach ends ((G.erase e).filter fun f => w f ≤ w e) (ends e).1 (ends e).2 :=
      (replace e eg eh).mono (by
        intro a ha
        obtain ⟨inH,le⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hs inH,le⟩)
    obtain ⟨q,qOpt,_,qReduced⟩ :=
      cycle_maximum_omittable (fun a b => (opt.2.1.1 a b).mono (opt.1.trans sub)) p
    have tReduced := sparse_preserves_optimum hs
      (fun a h h' => replace a (Finset.mem_of_mem_erase h) h') opt
    have le := tReduced.2.2 q qReduced.1 qReduced.2.1
    exact ⟨opt.1.trans sub,opt.2.1,fun u hu ut => le.trans (qOpt.2.2 u hu ut)⟩
termination_by G.card
decreasing_by exact Finset.card_erase_lt_of_mem eg

theorem added_vertex_paths
    {oldEnds : E → V × V} {newEnds : E → Sum V Unit × Sum V Unit}
    {w : E → ℤ} {G T added : Finset E}
    (old : Optimal oldEnds w G T)
    (embed : ∀ e ∈ G, newEnds e = (Sum.inl (oldEnds e).1, Sum.inl (oldEnds e).2))
    (e : E) (he : e ∈ G ∪ added) (omitEdge : e ∉ T ∪ added) :
    Reach newEnds ((T ∪ added).filter fun f => w f ≤ w e) (newEnds e).1 (newEnds e).2 := by
  classical
  have oldEdge : e ∈ G := (Finset.mem_union.mp he).resolve_right
    (fun h => omitEdge (Finset.mem_union.mpr (.inr h)))
  have lift {F : Finset E} (hf : F ⊆ G) (ht : F ⊆ (T ∪ added).filter (fun f => w f ≤ w e))
      {x y : V} {path : List V} (walk : Walk oldEnds F x path y) :
      Walk newEnds ((T ∪ added).filter fun f => w f ≤ w e)
        (Sum.inl x) (path.map Sum.inl) (Sum.inl y) := by
    induction walk with
    | nil x => exact .nil _
    | cons f j _ ih =>
      refine .cons (ht f) ?_ ih
      unfold Joins
      rw [embed _ (hf f)]
      rcases j with h | h
      · exact .inl (by simp [h])
      · exact .inr (by simp [h])
  obtain ⟨path,walk⟩ := optimal_threshold_path old oldEdge
  have lifted := lift (F:=T.filter (fun f => w f ≤ w e))
    (fun f h => old.1 (Finset.mem_of_mem_filter f h))
    (fun f h => Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl (Finset.mem_filter.mp h).1),
      (Finset.mem_filter.mp h).2⟩) walk
  rw [embed e oldEdge]
  exact ⟨_,lifted⟩

/-- Keep the old MST and the edges incident to the new vertex. Any optimum
found on that reduced edge set is also optimal in the enlarged graph. -/
theorem added_vertex_reduction
    {oldEnds : E → V × V} {newEnds : E → Sum V Unit × Sum V Unit}
    {w : E → ℤ} {G T added output : Finset E}
    (old : Optimal oldEnds w G T)
    (embed : ∀ e ∈ G, newEnds e = (Sum.inl (oldEnds e).1, Sum.inl (oldEnds e).2))
    (out : Optimal newEnds w (T ∪ added) output) :
    Optimal newEnds w (G ∪ added) output := by
  classical
  exact sparse_preserves_optimum (Finset.union_subset_union old.1 (fun _ h => h))
    (added_vertex_paths old embed) out

/-- This update scans only the previous tree and the new incident edges. -/
def updateWithVertex [DecidableEq V] (ends : E → Sum V Unit × Sum V Unit)
    (w : E → ℤ) (oldTree incident : List E) : Finset E :=
  kruskal ends w (oldTree ++ incident)

theorem updateWithVertex_correct [DecidableEq V]
    {oldEnds : E → V × V} {newEnds : E → Sum V Unit × Sum V Unit}
    {w : E → ℤ} {G : Finset E} {oldTree incident : List E}
    (old : Optimal oldEnds w G oldTree.toFinset)
    (embed : ∀ e ∈ G, newEnds e = (Sum.inl (oldEnds e).1, Sum.inl (oldEnds e).2))
    (connected : Connected newEnds (G ∪ incident.toFinset)) :
    Optimal newEnds w (G ∪ incident.toFinset)
      (updateWithVertex newEnds w oldTree incident) := by
  classical
  have reduced : Connected newEnds (oldTree.toFinset ∪ incident.toFinset) := by
    intro x y
    apply Reach.replace (connected x y)
    intro e ha
    by_cases keep : e ∈ oldTree.toFinset ∪ incident.toFinset
    · exact Reach.edge keep (.inl (Prod.eta _).symm)
    · exact (added_vertex_paths old embed e ha keep).mono (Finset.filter_subset _ _)
  have k := kruskal_optimal newEnds w (oldTree ++ incident) (by
    rw [List.toFinset_append]
    exact reduced)
  exact added_vertex_reduction old embed (by
    simpa [updateWithVertex,List.toFinset_append] using k)

end CLRS.SpanningTrees
