import MaximumFlow.Network
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]

def incoming (f : Matrix V R) (v : V) : R := ∑ u, f u v
def outgoing (f : Matrix V R) (v : V) : R := ∑ u, f v u

/-- At the source use its outgoing flow; at other vertices use incoming
flow. At nonterminal vertices these two totals coincide. -/
def vertexLoad (f : Matrix V R) (s v : V) : R :=
  if v = s then outgoing f v else incoming f v

def VertexFeasible [LE R] (c f : Matrix V R) (l : V → R) (s t : V) : Prop :=
  Feasible c f s t ∧ ∀ v, vertexLoad f s v ≤ l v

/-- Sum.inl v is the input half, and Sum.inr v is the output half. -/
def splitVertices (f : Matrix V R) (l : V → R) : Matrix (V ⊕ V) R
  | .inl u, .inr v => if u = v then l u else 0
  | .inr u, .inl v => f u v
  | _, _ => 0

def projectVertices (g : Matrix (V ⊕ V) R) : Matrix V R :=
  fun u v => g (.inr u) (.inl v)

theorem net_split_input (f : Matrix V R) (l : V → R) (v : V) :
    net (splitVertices f l) (.inl v) = l v - incoming f v := by
  simp [net_eq_sub, incoming, Fintype.sum_sum_type, splitVertices]

theorem net_split_output (f : Matrix V R) (l : V → R) (v : V) :
    net (splitVertices f l) (.inr v) = outgoing f v - l v := by
  simp [net_eq_sub, outgoing, Fintype.sum_sum_type, splitVertices]

theorem splitVertices_feasible [PartialOrder R] [IsOrderedAddMonoid R]
    {c f : Matrix V R} {l : V → R} {s t : V} (h : VertexFeasible c f l s t) :
    Feasible (splitVertices c l) (splitVertices f (vertexLoad f s)) (.inl s) (.inr t) := by
  have hn (v : V) : 0 ≤ vertexLoad f s v := by
    unfold vertexLoad
    split <;> exact Finset.sum_nonneg fun u _ => h.1.nonneg _ _
  constructor
  · intro u v
    cases u <;> cases v <;> simp [splitVertices, h.1.nonneg,
      apply_ite (fun x : R => 0 ≤ x), hn]
  · intro u v
    cases u <;> cases v <;> simp [splitVertices, h.1.capacity]
    split <;> simp [h.2]
  · intro v hs ht
    cases v with
    | inl v =>
      rw [net_split_input,vertexLoad,if_neg (by simpa using hs),sub_self]
    | inr v =>
      rw [net_split_output,vertexLoad]
      split
      · exact sub_self _
      · rename_i hne
        simpa [outgoing, incoming, net_eq_sub] using h.1.conserve v hne (by simpa using ht)

theorem split_project_vertices [PartialOrder R] {c : Matrix V R} {l : V → R} {s t : V}
    {g : Matrix (V ⊕ V) R} (h : Feasible (splitVertices c l) g (.inl s) (.inr t)) :
    splitVertices (projectVertices g) (fun v => g (.inl v) (.inr v)) = g := by
  funext u v
  cases u <;> cases v
  · exact (h.zero_of_capacity_zero rfl).symm
  · rename_i u v
    by_cases q : u = v
    · simp [splitVertices, q]
    · simpa [splitVertices, q] using (h.zero_of_capacity_zero (u:=.inl u) (v:=.inr v)
        (by simp [splitVertices,q])).symm
  · rfl
  · exact (h.zero_of_capacity_zero rfl).symm

theorem projectVertices_feasible [PartialOrder R]
    {c : Matrix V R} {l : V → R} {s t : V} {g : Matrix (V ⊕ V) R}
    (h : Feasible (splitVertices c l) g (.inl s) (.inr t)) (ne : s ≠ t) :
    VertexFeasible c (projectVertices g) l s t ∧ value g (.inl s) = value (projectVertices g) s := by
  let f := projectVertices g
  let d := fun v => g (.inl v) (.inr v)
  have projectShape : splitVertices f d = g := split_project_vertices h
  have eq_in (v : V) (hne : v ≠ s) : d v = incoming f v := by
    have e := h.conserve (.inl v) (by simpa using hne) (by simp)
    rw [← projectShape,net_split_input] at e
    exact sub_eq_zero.mp e
  have eq_out (v : V) (hne : v ≠ t) : outgoing f v = d v := by
    have e := h.conserve (.inr v) (by simp) (by simpa using hne)
    rw [← projectShape,net_split_output] at e
    exact sub_eq_zero.mp e
  refine ⟨⟨⟨fun u v => h.nonneg _ _, fun u v => h.capacity _ _, ?_⟩, ?_⟩, ?_⟩
  · intro v hs ht
    rw [net_eq_sub]
    change outgoing f v - incoming f v = 0
    rw [eq_out v ht,eq_in v hs,sub_self]
  · intro v
    have bd : d v ≤ l v := by simpa [d,splitVertices] using h.capacity (.inl v) (.inr v)
    change vertexLoad f s v ≤ l v
    unfold vertexLoad
    split
    · rename_i e; rw [eq_out v (e ▸ ne)]; exact bd
    · rename_i e; rw [← eq_in v e]; exact bd
  · nth_rw 1 [← projectShape]
    change net (splitVertices f d) (.inl s) = net f s
    rw [net_split_input, ← eq_out s ne, net_eq_sub]
    rfl

theorem vertex_value_equivalence [PartialOrder R] [IsOrderedAddMonoid R]
    (c : Matrix V R) (l : V → R) {s t : V} (ne : s ≠ t) (z : R) :
    (∃ f, VertexFeasible c f l s t ∧ value f s = z) ↔
      ∃ g, Feasible (splitVertices c l) g (.inl s) (.inr t) ∧ value g (.inl s) = z := by
  constructor
  · rintro ⟨f, hf, e⟩
    refine ⟨splitVertices f (vertexLoad f s), splitVertices_feasible hf, ?_⟩
    change net (splitVertices f (vertexLoad f s)) (.inl s) = z
    rw [net_split_input]
    simpa [vertexLoad, value, net_eq_sub, outgoing, incoming] using e
  · rintro ⟨g, hg, e⟩
    obtain ⟨p, eq⟩ := projectVertices_feasible hg ne
    exact ⟨_, p, eq.symm.trans e⟩

omit [DecidableEq V] in
theorem split_vertex_count : Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
  rw [Fintype.card_sum, two_mul]

end CLRS.MaximumFlow
