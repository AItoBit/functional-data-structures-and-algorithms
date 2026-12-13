import SpanningTrees.Kruskal

namespace CLRS.SpanningTrees

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]

omit [DecidableEq E] [Fintype V] in
theorem crossing_cut (ends : E → V × V) (seen : Finset V) (e : E) :
    crossing ends seen e = true ↔ Crosses ends (fun x => x ∈ seen) e := by
  rw [crossing_true]
  unfold Crosses
  rw [and_comm (a := (ends e).2 ∈ seen)]

theorem primRun_optimal_of_exists (ends : E → V × V) (w : E → ℤ) (edges : List E)
    (root : V) (seen : Finset V) (chosen : Finset E)
    (sorted : edges.Pairwise (fun a b => w a ≤ w b))
    (inv : PrimInvariant ends root seen chosen)
    (opt : ∃ T, Optimal ends w edges.toFinset T ∧ chosen ⊆ T) :
    Optimal ends w edges.toFinset (primRun ends edges seen chosen).2 := by
  obtain ⟨T,ht,hsub⟩ := opt
  rw [primRun.eq_def]
  split
  next stop =>
    have all := prim_noCross_all ends edges seen root inv.root_seen
      (fun x y => (ht.2.1.1 x y).mono ht.1) stop
    have connected : Connected ends chosen := fun x y =>
      (inv.reached x (all x)).symm.trans (inv.reached y (all y))
    change Optimal ends w edges.toFinset chosen
    rw [tree_subset_eq ht.2.1 connected hsub]
    exact ht
  next e pick =>
    obtain ⟨hcross,em,hle⟩ := find_light w edges _ e sorted pick
    let side : V → Prop := fun x => x ∈ seen
    have respects : Respects ends side chosen := by
      intro f hf hc
      have ⟨hl,hr⟩ := inv.internal f hf
      exact hc.elim (fun h => h.2 hr) (fun h => h.1 hl)
    have light : Light ends w edges.toFinset side e := by
      refine ⟨List.mem_toFinset.mpr em,(crossing_cut _ _ _).mp hcross,?_⟩
      intro f fm fc
      exact hle f (List.mem_toFinset.mp fm) ((crossing_cut _ _ _).mpr fc)
    exact primRun_optimal_of_exists ends w edges root (insert (outside ends seen e) seen)
      (insert e chosen) sorted (inv.extend hcross) (safe_cut ht hsub respects light)
termination_by (Finset.univ \ seen).card
decreasing_by exact outside_decreasing _ _ hcross

/-- Prim's cut rule returns a minimum spanning tree whenever one exists.
The reference implementation scans a sorted edge list to choose the next
crossing edge. -/
theorem prim_optimal_of_exists (ends : E → V × V) (w : E → ℤ) (edges : List E) (root : V)
    (opt : ∃ T, Optimal ends w edges.toFinset T) :
    Optimal ends w edges.toFinset (prim ends w edges root) := by
  have eq : (sortedEdges w edges).toFinset = edges.toFinset := by
    ext e
    simpa only [List.mem_toFinset] using (sortedEdges_perm w edges).mem_iff (a := e)
  rw [← eq] at opt ⊢
  obtain ⟨T,ht⟩ := opt
  exact primRun_optimal_of_exists ends w (sortedEdges w edges) root {root} ∅
    (sortedEdges_sorted w edges) (prim_start ends root) ⟨T,ht,Finset.empty_subset _⟩

theorem prim_optimal (ends : E → V × V) (w : E → ℤ) (edges : List E) (root : V)
    (connected : Connected ends edges.toFinset) :
    Optimal ends w edges.toFinset (prim ends w edges root) :=
  prim_optimal_of_exists ends w edges root (optimal_exists connected)

end CLRS.SpanningTrees
