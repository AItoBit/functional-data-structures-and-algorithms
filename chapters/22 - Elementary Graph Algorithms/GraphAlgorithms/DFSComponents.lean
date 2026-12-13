import GraphAlgorithms.DFS

namespace CLRS.GraphAlgorithms.DFS

inductive Walk (adj : α → List α) : α → α → Prop
  | here : Walk adj u u
  | next : v ∈ adj u → Walk adj v w → Walk adj u w

theorem Walk.trans {adj : α → List α} {x y z : α} (a : Walk adj x y) (b : Walk adj y z) :
    Walk adj x z := by
  induction a with
  | here => exact b
  | next e _ ih => exact .next e (ih b)

theorem Walk.reverse {adj : α → List α} {x y : α}
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b) (w : Walk adj x y) : Walk adj y x := by
  induction w with
  | here => exact .here
  | next e _ ih => exact ih.trans (.next (sym _ _ e) .here)

theorem Explore.reachable [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} {root : α}
    (e : Explore adj xs s t trees) (starts : ∀ x ∈ xs, Walk adj root x) :
    ∀ x ∈ preorder trees, Walk adj root x := by
  induction e with
  | nil => simp
  | skip _ _ ih => exact ih (fun x hx => starts x (List.mem_cons_of_mem _ hx))
  | @visit s v t children xs r rest _ child tail ihc ihr =>
    intro x hit
    have route := starts v (by simp)
    simp only [preorder_cons,Tree.preorder_node,List.mem_append,List.mem_cons] at hit
    rcases hit with (rfl | hit) | hit
    · exact route
    · exact ihc (fun y hy => route.trans (.next hy .here)) x hit
    · exact ihr (fun y hy => starts y (List.mem_cons_of_mem _ hy)) x hit

def rootOf [DecidableEq α] (ts : Forest α) (u : α) : Option α :=
  match ts with
  | [] => none
  | (Tree.node r cs)::rest =>
    if u ∈ r :: preorder cs then some r else rootOf rest u

theorem rootOf_miss [DecidableEq α] (ts : Forest α) (u : α) (h : u ∉ preorder ts) :
    rootOf ts u = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | node r cs =>
      simp only [preorder_cons,Tree.preorder_node,List.mem_append,not_or] at h
      simpa [rootOf,h.1] using ih h.2

theorem rootOf_some [DecidableEq α] (ts : Forest α) (u : α) (h : u ∈ preorder ts) :
    ∃ r, rootOf ts u = some r := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    cases t with
    | node r cs =>
      simp only [preorder_cons,Tree.preorder_node,List.mem_append] at h
      by_cases hm : u ∈ r :: preorder cs
      · exact ⟨r,by simp [rootOf,hm]⟩
      · simpa [rootOf,hm] using ih (h.resolve_left hm)

theorem Explore.root_path [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees) :
    ∀ u v, rootOf trees u = some v → Walk adj v u := by
  induction e with
  | nil => simp [rootOf]
  | skip _ _ ih => exact ih
  | @visit s r t children xs last tail _ child _ _ iht =>
    intro u v
    by_cases h : u ∈ r :: preorder children
    · simp [rootOf,h]
      intro eq
      subst v
      rcases List.mem_cons.mp h with rfl | h
      · exact .here
      · exact child.reachable (fun _ x => .next x .here) _ h
    · simpa [rootOf,h] using iht u v

theorem Explore.root_edges [DecidableEq α] {adj : α → List α}
    {xs : List α} {s t : Finset α} {trees : Forest α} (e : Explore adj xs s t trees)
    (sym : ∀ a b, b ∈ adj a → a ∈ adj b) :
    ∀ u v, u ∈ preorder trees → v ∈ preorder trees → v ∈ adj u →
      rootOf trees u = rootOf trees v := by
  induction e with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit s r mid children xs t rest _ child tail _ ihr =>
    intro u v um vm edge
    simp only [preorder_cons,Tree.preorder_node,List.mem_append] at um vm
    have closed (a b : α) (ha : a ∈ r :: preorder children) (hb : b ∈ adj a) : b ∈ mid := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact child.candidates _ hb
      · exact child.closed a ha b hb
    by_cases uh : u ∈ r :: preorder children <;> by_cases vh : v ∈ r :: preorder children
    · simp [rootOf,uh,vh]
    · exact False.elim (tail.fresh v (vm.resolve_left vh) (closed u v uh edge))
    · exact False.elim (tail.fresh u (um.resolve_left uh) (closed v u vh (sym _ _ edge)))
    · simpa [rootOf,uh,vh] using ihr u v (um.resolve_left uh) (vm.resolve_left vh) edge

/-- Exercise 22.3-12. Label each vertex by the root of its DFS tree. In an
undirected graph the equal-label classes are exactly the components. -/
theorem dfs_components (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ x, x ∈ order) (sym : ∀ a b, b ∈ adj a → a ∈ adj b) (u v : Fin n) :
    rootOf (forest adj order) u = rootOf (forest adj order) v ↔ Walk adj u v := by
  have cert := forest_spec adj order
  constructor
  · intro h
    obtain ⟨r,eq⟩ := rootOf_some _ u (forest_complete adj order all u)
    exact (cert.root_path u r eq).reverse sym |>.trans
      (cert.root_path v r (h.symm.trans eq))
  · intro path
    induction path with
    | here => rfl
    | next edge _ ih =>
      exact (cert.root_edges sym _ _ (forest_complete adj order all _)
        (forest_complete adj order all _) edge).trans ih

end CLRS.GraphAlgorithms.DFS
