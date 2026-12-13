import ApproximationAlgorithms.IncidentTree
import Mathlib.Data.Finset.Max

namespace CLRS.ApproximationAlgorithms.IncidentTree

variable {V E R : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every cycle edge has an alternative cycle edge at each endpoint.
The minimum edge of such a cycle cannot be nominated by either endpoint. -/
theorem nominations_acyclic (ends : E → V × V) (w : E → R) (pick : V → Option E)
    (strict : Function.Injective w)
    (isIncident : ∀ v e, pick v=some e → Incident ends v e)
    (isMax : ∀ v e f, pick v=some e → Incident ends v f → w f ≤ w e)
    (C : Finset E) (hn : C.Nonempty) (sub : C ⊆ selected pick)
    (cycle : ∀ e ∈ C, ∀ v, Incident ends v e →
      ∃ f ∈ C, f≠e ∧ Incident ends v f) : False := by
  obtain ⟨e,he,low⟩ := Finset.exists_min_image C w hn
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp (sub he)).2
  obtain ⟨f,hf,ne,fi⟩ := cycle e he v (isIncident v e hv)
  have eql : w f = w e := le_antisymm (isMax v e f hv fi) (low f hf)
  exact ne (strict eql)

/-- The factor-two guarantee survives extension of the forest with nonnegative
edges. This lemma applies to any completed spanning-tree extension. -/
theorem completion_bound (w : E → R) (S A T : Finset E) (sa : S ⊆ A)
    (nonneg : ∀ e ∈ A, 0 ≤ w e)
    (half : weight w T ≤ 2*weight w S) :
    weight w T ≤ 2*weight w A :=
  half.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg sa (fun e he _ => nonneg e he)) (by norm_num))

theorem selectedEdges_acyclic {n k : ℕ} (ends : EdgeId k → Vertex n × Vertex n)
    (w : EdgeId k → R) (strict : Function.Injective w)
    (C : Finset (EdgeId k)) (hn : C.Nonempty) (sub : C ⊆ (selectedEdges ends w).toFinset)
    (cycle : ∀ e ∈ C, ∀ v, Incident ends v e →
      ∃ f ∈ C, f≠e ∧ Incident ends v f) : False := by
  refine nominations_acyclic ends w (bestChoice ends w) strict
    (fun _ _ => bestChoice_incident ends w) ?_ C hn ?_ cycle
  · intro v e f h fi
    have le := bestChoice_maximal ends w f v fi
    simpa [vertexValue,h] using le
  · exact fun i hi => (selectedEdges_spec ends w i).mp (List.mem_toFinset.mp (sub hi))

end CLRS.ApproximationAlgorithms.IncidentTree
