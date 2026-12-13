import GraphAlgorithms.DFS
import GraphAlgorithms.Topo
import GraphAlgorithms.SCC
import Mathlib.Data.List.Nodup

namespace CLRS.GraphAlgorithms
namespace Topo

open DFS SCC

def ofAdj (adj : Fin n → List (Fin n)) : Digraph (Fin n) :=
  fun a b => decide (b ∈ adj a)

def Acyclic (edge : Digraph (Fin n)) : Prop :=
  ∀ a b, edge a b = true → ¬ Reach edge b a

theorem explore_reaches {adj : Fin n → List (Fin n)} {xs : List (Fin n)}
    {s t : Finset (Fin n)} {trees : Forest (Fin n)}
    (e : Explore adj xs s t trees) :
    ∀ x ∈ preorder trees, ∃ a ∈ xs, Reach (ofAdj adj) a x := by
  induction e with
  | nil => simp
  | skip _ e ih =>
    intro x h
    obtain ⟨a,ma,p⟩ := ih x h
    exact ⟨a,List.mem_cons_of_mem _ ma,p⟩
  | @visit s v t children xs r rest hv child tail ic it =>
    intro x hx
    simp only [preorder_cons,Tree.preorder_node,List.mem_append,List.mem_cons] at hx
    rcases hx with (rfl | hx) | hx
    · exact ⟨x,List.mem_cons_self,.refl _⟩
    · obtain ⟨a,ma,p⟩ := ic x hx
      exact ⟨v,List.mem_cons_self,reach_trans (.edge (decide_eq_true ma)) p⟩
    · obtain ⟨a,ma,p⟩ := it x hx
      exact ⟨a,List.mem_cons_of_mem _ ma,p⟩

private def leaveVertex : Event α → Option α
  | .leave a => some a
  | .enter _ _ => none

def revPost (trees : Forest α) : List α :=
  ((events none trees).filterMap leaveVertex).reverse

@[simp] theorem event_nil (parent : Option α) : events parent ([] : Forest α) = [] := by
  rw [events.eq_def]

@[simp] theorem event_cons (parent : Option α) (t : Tree α) (ts : Forest α) :
    events parent (t :: ts) = t.events parent ++ events parent ts := by
  rw [events.eq_def]

@[simp] theorem event_node (parent : Option α) (a : α) (cs : Forest α) :
    (Tree.node a cs).events parent = .enter a parent :: events (some a) cs ++ [.leave a] := by
  rw [Tree.events.eq_def]

theorem revPost_events (p q : Option α) (trees : Forest α) :
    (events p trees).filterMap leaveVertex = (events q trees).filterMap leaveVertex := by
  induction trees with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | node a cs =>
      simp only [event_cons, event_node, List.filterMap_append, List.filterMap_cons,
        leaveVertex, Option.toList_none, List.nil_append]
      rw [ih]

@[simp] theorem revPost_nil : revPost ([] : Forest α) = [] := by
  simp [revPost]

theorem revPost_cons (a : α) (cs ts : Forest α) :
    revPost (.node a cs :: ts) = revPost ts ++ a :: revPost cs := by
  simp only [revPost,event_cons,event_node,List.filterMap_append,
    List.filterMap_cons,leaveVertex,Option.toList_none,List.nil_append,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.singleton_append]
  rw [revPost_events (some a) none cs]
  simp

theorem revPost_perm (trees : Forest α) : (revPost trees).Perm (preorder trees) := by
  cases h : trees with
  | nil => simp
  | cons t ts =>
    cases t with
    | node a cs =>
      rw [revPost_cons,preorder_cons,Tree.preorder_node]
      exact List.perm_append_comm.trans ((revPost_perm cs).cons a |>.append (revPost_perm ts))
termination_by sizeOf trees
decreasing_by all_goals simp_all [List.cons.sizeOf_spec,Tree.node.sizeOf_spec] <;> omega

theorem dfs_ordered {adj : Fin n → List (Fin n)} (dag : Acyclic (ofAdj adj))
    {xs : List (Fin n)} {s t : Finset (Fin n)} {trees : Forest (Fin n)}
    (e : Explore adj xs s t trees) : Ordered (ofAdj adj) (revPost trees) := by
  induction e with
  | nil => simp [Ordered]
  | skip _ e ih => exact ih
  | @visit s a t cs xs r ts ha child tail ic it =>
    rw [revPost_cons]
    have loop (v : Fin n) : ofAdj adj v v = false := by
      by_cases h : ofAdj adj v v = true
      · exact (dag v v h (.refl v)).elim
      · exact Bool.eq_false_iff.mpr h
    refine ⟨List.pairwise_append.mpr ⟨it.1, ?_, ?_⟩, fun v _ => loop v⟩
    · refine List.pairwise_cons.mpr ⟨?_, ic.1⟩
      intro b hb
      by_cases bad : ofAdj adj b a = true
      · obtain ⟨x,hx,p⟩ := explore_reaches child b ((revPost_perm cs).mem_iff.mp hb)
        exact (dag b a bad (reach_trans (.edge (decide_eq_true hx)) p)).elim
      · exact Bool.eq_false_iff.mpr bad
    · intro u hu v hv
      have uFresh := tail.fresh u ((revPost_perm ts).mem_iff.mp hu)
      by_cases bad : ofAdj adj v u = true
      · have m : u ∈ adj v := of_decide_eq_true bad
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (uFresh (child.candidates u m)).elim
        · exact (uFresh (child.closed v ((revPost_perm cs).mem_iff.mp hv) u m)).elim
      · exact Bool.eq_false_iff.mpr bad

/-- CLRS topological sort inserts each vertex at the front when it finishes. -/
def byFinish (adj : Fin n → List (Fin n)) (order : List (Fin n)) : List (Fin n) :=
  (DFS.run adj order).finished

theorem byFinish_spec (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ a, a ∈ order) (dag : Acyclic (ofAdj adj)) :
    (byFinish adj order).Perm (List.finRange n) ∧ Ordered (ofAdj adj) (byFinish adj order) := by
  have q : byFinish adj order = revPost (forest adj order) := by
    unfold byFinish DFS.run State.finished revPost
    congr 2
    funext e
    cases e <;> rfl
  rw [q]
  refine ⟨?_,dfs_ordered dag (forest_spec adj order)⟩
  refine (revPost_perm _).trans ?_
  apply List.perm_iff_count.mpr
  intro a
  rw [List.count_eq_one_of_mem (forest_spec adj order).nodup (forest_complete adj order all a),
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange a)]

end Topo
end CLRS.GraphAlgorithms
