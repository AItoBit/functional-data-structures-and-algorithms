import ApproximationAlgorithms.VertexCoverIndexed

namespace CLRS.ApproximationAlgorithms.VertexCover

/-- 35-4: the very same greedy scan gives a factor-two maximum-matching bound. -/
theorem matching_two_approx [DecidableEq V] (E M : List (Edge V))
    (simple : ∀ e ∈ E, e.1 ≠ e.2) (matching : M.Pairwise Independent)
    (sub : ∀ e ∈ M, e ∈ E) :
    M.length ≤ 2*(compute E).chosen.length := by
  have inv := fold_valid E empty empty_valid simple
  have h := matching_lower M (compute E).cover matching
    (fun e he => fold_covers E empty e (sub e he))
  exact h.trans inv.2.2.le

theorem unmatched_vertices_independent [DecidableEq V] (E : List (Edge V))
    {u v : V} (hu : u ∉ (compute E).cover) (hv : v ∉ (compute E).cover) :
    (u,v) ∉ E := by
  intro h
  exact (fold_covers E empty (u,v) h).elim hu hv

/-- The only possible selected edge contributes two vertices, while one
endpoint already covers a graph consisting of one edge. -/
example : (compute ([(0,1)] : List (Edge (Fin 2)))).cover.card = 2 := by decide
example : Covers ({0} : Finset (Fin 2)) [(0,1)] := by
  intro e h
  have eq := List.mem_singleton.mp h
  simp [eq]

/-- Selecting a middle edge of a four-vertex path is maximal but suboptimal. -/
def pathFour : List (Edge (Fin 4)) := [(1,2),(0,1),(2,3)]

example : (compute pathFour).chosen.length = 1 := by decide
example : ([(0,1),(2,3)] : List (Edge (Fin 4))).Pairwise Independent := by simp [Independent]

end CLRS.ApproximationAlgorithms.VertexCover
