import GraphAlgorithms.DFSComponents

namespace CLRS.GraphAlgorithms.DFS

inductive VertexPath (adj : α → List α) : α → α → List α → Prop
  | here : VertexPath adj u u [u]
  | next : v ∈ adj u → VertexPath adj v w vs → VertexPath adj u w (u :: vs)

theorem VertexPath.walk {adj : α → List α} {x y : α} {path : List α}
    (p : VertexPath adj x y path) : Walk adj x y := by
  induction p with
  | here => exact .here
  | next e _ ih => exact .next e ih

theorem VertexPath.suffix_of_mem {adj : α → List α} {x y z : α} {path : List α}
    (p : VertexPath adj x y path) (h : z ∈ path) :
    ∃ qs, VertexPath adj z y qs ∧ List.Sublist qs path := by
  induction p with
  | @here x =>
    have : z = x := by simpa using h
    subst z
    exact ⟨_,.here,.refl _⟩
  | @next u v w vs edge p ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · exact ⟨_,.next edge p,.refl _⟩
    · obtain ⟨qs,np,sub⟩ := ih rest
      exact ⟨qs,np,sub.cons _⟩

/-- Loop erasure produces a simple path, using induction on the original
walk and keeping a suffix when the new first vertex repeats. -/
theorem Walk.simple_path [DecidableEq α] {adj : α → List α} {u v : α} (w : Walk adj u v) :
    ∃ path, VertexPath adj u v path ∧ path.Nodup := by
  induction w with
  | here => exact ⟨_,.here,by simp⟩
  | @next u v w e _ ih =>
    obtain ⟨path,p,nd⟩ := ih
    by_cases h : u ∈ path
    · obtain ⟨qs,q,sub⟩ := p.suffix_of_mem h
      exact ⟨qs,q,nd.sublist sub⟩
    · exact ⟨u::path,.next e p,List.nodup_cons.mpr ⟨h,nd⟩⟩

/-- Remove both directed appearances of an undirected edge. -/
def withoutEdge [DecidableEq α] (adj : α → List α) (a b : α) (u : α) : List α :=
  (adj u).filter fun v => decide (¬(u=a ∧ v=b) ∧ ¬(u=b ∧ v=a))

theorem withoutEdge_symmetric [DecidableEq α] {adj : α → List α}
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b) (a b u v : α)
    (h : v ∈ withoutEdge adj a b u) : u ∈ withoutEdge adj a b v := by
  simp only [withoutEdge,List.mem_filter,decide_eq_true_eq] at h ⊢
  exact ⟨sym u v h.1,fun h' => h.2.2 ⟨h'.2,h'.1⟩,
    fun h' => h.2.1 ⟨h'.2,h'.1⟩⟩

theorem withoutEdge_routes [DecidableEq α] {adj : α → List α} {a b x y : α}
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b)
    (rest : Walk (withoutEdge adj a b) a b) (w : Walk adj x y) :
    Walk (withoutEdge adj a b) x y := by
  induction w with
  | here => exact .here
  | @next u v z edge _ ih =>
    by_cases forward : u = a ∧ v = b
    · obtain ⟨rfl,rfl⟩ := forward
      exact rest.trans ih
    by_cases backward : u = b ∧ v = a
    · obtain ⟨rfl,rfl⟩ := backward
      exact (rest.reverse (withoutEdge_symmetric sym _ _)).trans ih
    · exact .next (by
        simp only [withoutEdge,List.mem_filter,decide_eq_true_eq]
        exact ⟨edge,forward,backward⟩) ih

/-- In a connected graph, a bridge is an edge whose removal makes some
pair unreachable. A simple cycle through that edge is represented by
its simple alternative path together with the edge that closes it. -/
def Bridge [DecidableEq α] (adj : α → List α) (a b : α) : Prop :=
  ∃ x y, ¬Walk (withoutEdge adj a b) x y

def OnSimpleCycle [DecidableEq α] (adj : α → List α) (a b : α) : Prop :=
  ∃ path, VertexPath (withoutEdge adj a b) a b path ∧ path.Nodup

theorem bridge_iff_no_cycle [DecidableEq α] {adj : α → List α} {a b : α}
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b) (connected : ∀ x y, Walk adj x y) :
    Bridge adj a b ↔ ¬OnSimpleCycle adj a b := by
  constructor
  · intro ⟨x,y,h⟩ ⟨_,p,_⟩
    exact h (withoutEdge_routes sym p.walk (connected x y))
  · intro avoid
    exact ⟨a,b,fun w => avoid w.simple_path⟩

end CLRS.GraphAlgorithms.DFS
