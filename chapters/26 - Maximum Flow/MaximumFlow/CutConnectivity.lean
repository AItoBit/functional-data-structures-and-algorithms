import MaximumFlow.Network

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]

theorem cutCapacity_complement {c : Matrix V R} (symm : ∀ u v, c u v = c v u)
    (S : Finset V) : cutCapacity c (Finset.univ \ S) = cutCapacity c S := by
  unfold cutCapacity
  rw [show Finset.univ \ (Finset.univ \ S) = S by ext v; simp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => symm v u

def NontrivialCut (S : Finset V) : Prop :=
  S.Nonempty ∧ (Finset.univ \ S).Nonempty

variable [PartialOrder R]

/-- Every undirected cut can be oriented so that the fixed root is on the
source side, and it then separates that root from a second vertex. For a
unit-capacity symmetric network these cuts count undirected crossing edges. -/
theorem root_cut_lower_bound {c : Matrix V R} (symm : ∀ u v, c u v = c v u)
    (root : V) (b : R) :
    (∀ v, v ≠ root → ∀ S : Finset V, root ∈ S → v ∉ S → b ≤ cutCapacity c S) ↔
      ∀ S : Finset V, NontrivialCut S → b ≤ cutCapacity c S := by
  constructor
  · intro h S ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    by_cases hr : root ∈ S
    · have hnot := (Finset.mem_sdiff.mp hv).2
      exact h v (fun e => hnot (e ▸ hr)) S hr hnot
    · have hnot : u ∉ Finset.univ \ S := fun e => (Finset.mem_sdiff.mp e).2 hu
      rw [← cutCapacity_complement symm S]
      exact h u (fun e => hr (e ▸ hu)) _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩) hnot
  · intro h v _ S hr hv
    exact h S ⟨⟨root, hr⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩

/-- If each fixed-root query supplies a minimum terminal cut, a global
minimum capacity is the smallest of the query values. -/
theorem minimum_among_root_queries {c : Matrix V R} (symm : ∀ u v, c u v = c v u)
    (root : V) (query : V → Finset V)
    (hq : ∀ v, v ≠ root → root ∈ query v ∧ v ∉ query v ∧
      ∀ S : Finset V, root ∈ S → v ∉ S → cutCapacity c (query v) ≤ cutCapacity c S)
    (S : Finset V) (hS : NontrivialCut S)
    (hmin : ∀ T, NontrivialCut T → cutCapacity c S ≤ cutCapacity c T) :
    (∀ v, v ≠ root → cutCapacity c S ≤ cutCapacity c (query v)) ∧
      ∃ v, v ≠ root ∧ cutCapacity c (query v) = cutCapacity c S := by
  have lb : ∀ v, v ≠ root → cutCapacity c S ≤ cutCapacity c (query v) := by
    intro v hv
    obtain ⟨hr, hn, _⟩ := hq v hv
    exact hmin _ ⟨⟨root, hr⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩⟩
  refine ⟨lb, ?_⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hS
  by_cases hr : root ∈ S
  · have hn := (Finset.mem_sdiff.mp hv).2
    have hne : v ≠ root := fun e => hn (e ▸ hr)
    exact ⟨v, hne, le_antisymm ((hq v hne).2.2 _ hr hn) (lb v hne)⟩
  · have hne : u ≠ root := fun e => hr (e ▸ hu)
    have ub := (hq u hne).2.2 (Finset.univ \ S)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩)
      (fun e => (Finset.mem_sdiff.mp e).2 hu)
    rw [cutCapacity_complement symm S] at ub
    exact ⟨u, hne, le_antisymm ub (lb u hne)⟩

end CLRS.MaximumFlow
