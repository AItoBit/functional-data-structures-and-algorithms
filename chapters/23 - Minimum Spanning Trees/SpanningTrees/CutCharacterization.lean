import SpanningTrees.CutExercises

namespace CLRS.SpanningTrees

variable {E V : Type*} [DecidableEq E]

theorem optimal_of_fundamental_light_aux {ends : E → V × V} {w : E → ℤ} {G s t : Finset E}
    (subS : s ⊆ G) (treeS : Tree ends s) (opt : Optimal ends w G t)
    (light : ∀ f ∈ s, Light ends w G (Fundamental ends s f) f) : Optimal ends w G s := by
  if sub : s ⊆ t then
    rwa [tree_subset_eq opt.2.1 treeS.1 sub]
  else
    have ex : ∃ f ∈ s, f ∉ t := by
      classical
      by_contra nf
      push_neg at nf
      exact sub (fun f hf => nf f hf)
    obtain ⟨f,fs,ft⟩ := ex
    obtain ⟨g,gt,gs,eq,hop⟩ := optimal_exchange_of_fundamental_light subS treeS opt fs ft (light f fs)
    let t' := insert f (t.erase g)
    exact optimal_of_fundamental_light_aux subS treeS hop light
termination_by (t \ s).card
decreasing_by
  have iden : (insert f (t.erase g)) \ s = (t \ s).erase g := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨rfl|⟨hn,hm⟩,hs⟩
      · exact (hs fs).elim
      · exact ⟨hn,hm,hs⟩
    · exact fun ⟨hn,hm,hs⟩ => ⟨.inr ⟨hn,hm⟩,hs⟩
  rw [iden]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨gt,gs⟩)

/-- The fundamental-cut optimality condition is both necessary and
sufficient, including when some of the weights tie. -/
theorem optimal_iff_fundamental_light {ends : E → V × V} {w : E → ℤ} {G s : Finset E}
    (subS : s ⊆ G) (treeS : Tree ends s) :
    Optimal ends w G s ↔ ∀ f ∈ s, Light ends w G (Fundamental ends s f) f := by
  refine ⟨fun h f hf => optimal_edge_light h hf,?_⟩
  intro hl
  obtain ⟨t,ht⟩ := optimal_exists (w:=w) (fun u v => (treeS.1 u v).mono subS)
  exact optimal_of_fundamental_light_aux subS treeS ht hl

end CLRS.SpanningTrees
