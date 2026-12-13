import SpanningTrees.CutOptimal
import SpanningTrees.SecondExchange

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

/-- Cycle property, allowing tied weights: if an edge has an alternative
path made of no heavier edges, removing it preserves the minimum value. -/
theorem remove_heavy_preserves {ends : E → V × V} {w : E → ℤ}
    {G t : Finset E} {e : E} (op : Optimal ends w G t)
    (path : Reach ends ((G.erase e).filter fun f => w f ≤ w e) (ends e).1 (ends e).2) :
    ∃ s, Optimal ends w G s ∧ s ⊆ G.erase e := by
  classical
  by_cases et : e ∈ t
  · have cut := fundamental_cross op.2.1 et
    obtain ⟨l,r⟩ | ⟨l,r⟩ := cut
    · obtain ⟨vs,h,nd⟩ := path.simple
      obtain ⟨f,hf,a,b,jf,ha,hb,_,_,_,_⟩ := h.crossing_bridge nd _ l r
      have mf := (Finset.mem_filter.mp hf).1
      have fw := (Finset.mem_filter.mp hf).2
      have fn : f ≠ e := (Finset.mem_erase.mp mf).1
      have cross := crosses_with jf ha hb
      have ft : f ∉ t := fun ht =>
        fundamental_respects f (Finset.mem_erase.mpr ⟨fn,ht⟩) cross
      have tr := fundamental_swap op.2.1 et ft cross
      let s := insert f (t.erase e)
      have sg : s ⊆ G.erase e := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact mf
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, op.1 (Finset.mem_of_mem_erase hx)⟩
      have cost : weight w s ≤ weight w t := by
        dsimp only [s]
        rw [weight_swap et ft]
        omega
      exact ⟨s,⟨sg.trans (Finset.erase_subset _ _),tr,fun q hq htree =>
        cost.trans (op.2.2 q hq htree)⟩,sg⟩
    · exact (l (Reach.refl _ _ _)).elim
  · exact ⟨t,op,fun x hx => Finset.mem_erase.mpr ⟨fun eq => et (eq ▸ hx),op.1 hx⟩⟩

/-- An optimal tree of a larger edge set contained in the reduced graph
is still optimal after the deletion. -/
theorem remove_heavy_optimal {ends : E → V × V} {w : E → ℤ}
    {G t : Finset E} {e : E} (op : Optimal ends w G t)
    (path : Reach ends ((G.erase e).filter fun f => w f ≤ w e) (ends e).1 (ends e).2) :
    ∃ s, Optimal ends w (G.erase e) s ∧ weight w s = weight w t := by
  obtain ⟨s,os,sg⟩ := remove_heavy_preserves op path
  have preserve : Optimal ends w (G.erase e) s := ⟨sg,os.2.1,
    fun q qg qt => os.2.2 q (qg.trans (Finset.erase_subset _ _)) qt⟩
  exact ⟨s,preserve,le_antisymm (os.2.2 t op.1 op.2.1) (op.2.2 s os.1 os.2.1)⟩

/-- Restricting a graph to its lightest representatives of parallel
classes preserves the minimum weight. The premise also allows any edge
whose endpoints coincide to be omitted. -/
theorem prune_parallel {ends : E → V × V} {w : E → ℤ}
    {G K t : Finset E} (op : Optimal ends w G t) (sub : K ⊆ G)
    (parallel : ∀ e ∈ G, e ∉ K →
      (ends e).1 = (ends e).2 ∨
      ∃ f ∈ K, Joins ends f (ends e).1 (ends e).2 ∧ w f ≤ w e) :
    ∃ s, Optimal ends w K s ∧ weight w s = weight w t := by
  classical
  by_cases eq : G = K
  · subst K
    exact ⟨t,op,rfl⟩
  have ng : ¬ G ⊆ K := fun h => eq (Finset.Subset.antisymm h sub)
  obtain ⟨e,eg,ek⟩ : ∃ e ∈ G, e ∉ K := by simpa [Finset.subset_iff] using ng
  have path : Reach ends ((G.erase e).filter fun f => w f ≤ w e) (ends e).1 (ends e).2 := by
    rcases parallel e eg ek with he | ⟨f,fk,joins,order⟩
    · rw [he]
      exact Reach.refl _ _ _
    · have ne : f ≠ e := fun h => ek (h ▸ fk)
      exact Reach.edge (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,sub fk⟩,order⟩) joins
  obtain ⟨a,oa,eqw⟩ := remove_heavy_optimal op path
  have sub' : K ⊆ G.erase e := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => ek (h ▸ hx),sub hx⟩
  have pm : ∀ x ∈ G.erase e, x ∉ K →
      (ends x).1 = (ends x).2 ∨
      ∃ y ∈ K, Joins ends y (ends x).1 (ends x).2 ∧ w y ≤ w x :=
    fun x hx => parallel x (Finset.mem_of_mem_erase hx)
  have decrease := Finset.card_erase_lt_of_mem eg
  obtain ⟨s,os,es⟩ := prune_parallel oa sub' pm
  exact ⟨s,os,es.trans eqw⟩
termination_by G.card
decreasing_by exact decrease

/-- An optimum on the remaining parallel representatives is also an
optimum of the full graph. -/
theorem parallel_optimum_original {ends : E → V × V} {w : E → ℤ}
    {G K t : Finset E} (op : Optimal ends w K t) (sub : K ⊆ G)
    (parallel : ∀ e ∈ G, e ∉ K →
      (ends e).1 = (ends e).2 ∨
      ∃ f ∈ K, Joins ends f (ends e).1 (ends e).2 ∧ w f ≤ w e) :
    Optimal ends w G t := by
  have c : Connected ends G := fun x y => (op.2.1.1 x y).mono (op.1.trans sub)
  obtain ⟨g,og⟩ := optimal_exists (w:=w) c
  obtain ⟨k,ok,eqw⟩ := prune_parallel og sub parallel
  refine ⟨op.1.trans sub,op.2.1,fun a ag atree => ?_⟩
  calc
    _ ≤ weight w k := op.2.2 k ok.1 ok.2.1
    _ = weight w g := eqw
    _ ≤ _ := og.2.2 a ag atree

end CLRS.SpanningTrees
