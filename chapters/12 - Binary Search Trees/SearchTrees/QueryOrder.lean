import SearchTrees.QueryPath
import SearchTrees.Bunyan

namespace CLRS.SearchTrees.Navigation

theorem search_whole [LinearOrder α] (k : α) (t : Tree α) (p : List (Frame α))
    (c : Cursor α) (h : (Query.search k t p).1 = some c) :
    c.whole = plug t p := by
  induction t generalizing p with
  | empty => simp [Query.search] at h
  | node l x r ihl ihr =>
    by_cases eq : k = x
    · simp [Query.search, eq] at h
      rw [← h]
      rfl
    · by_cases less : k < x
      · exact ihl (.fromLeft x r :: p) (by simpa [Query.search, eq, less] using h)
      · exact ihr (.fromRight l x :: p) (by simpa [Query.search, eq, less] using h)

theorem plug_inorder (t : Tree α) (p : List (Frame α)) :
    inorder (plug t p) = (past p).reverse ++ inorder t ++ future p := by
  induction p generalizing t with
  | nil => simp [plug, past, future]
  | cons f p ih =>
    cases f with
    | fromLeft x r =>
      simp only [plug, ih, past, future, inorder, List.append_assoc]
      rfl
    | fromRight l x =>
      simp only [plug, ih, past, future, inorder, List.reverse_cons, List.reverse_append,
        List.reverse_reverse, List.append_assoc, List.singleton_append]

theorem cursor_inorder (c : Cursor α) :
    inorder c.whole = c.before.reverse ++ c.key :: c.after := by
  simp [Cursor.whole, plug_inorder, Cursor.before, Cursor.after, inorder, List.reverse_append,
    List.append_assoc]

theorem cursor_inorder_reverse (c : Cursor α) :
    (inorder c.whole).reverse = c.after.reverse ++ c.key :: c.before := by
  rw [cursor_inorder]
  simp [List.reverse_append, List.reverse_cons, List.append_assoc]

private theorem boundary {α : Type*} [LinearOrder α]
    (x y : α) (pre post : List α) (h : (pre ++ x :: y :: post).Pairwise (· < ·)) :
    y ∈ pre ++ x :: y :: post ∧ x < y ∧
      ∀ a ∈ pre ++ x :: y :: post, x < a → y ≤ a := by
  have hh := List.pairwise_append.mp h
  have tail := List.pairwise_cons.mp hh.2.1
  refine ⟨List.mem_append_right _ (by simp), tail.1 y (by simp), ?_⟩
  intro a ha xa
  rcases List.mem_append.mp ha with h | h
  · exact (lt_asymm (hh.2.2 a h x (by simp)) xa).elim
  · rcases List.mem_cons.mp h with rfl | h
    · exact (lt_irrefl _ xa).elim
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact ((List.pairwise_cons.mp tail.2).1 a h).le

theorem successor_is_least [LinearOrder α] (c d : Cursor α)
    (h : Valid c.whole) (e : (next c).1 = some d) :
    d.key ∈ inorder c.whole ∧ c.key < d.key ∧
      ∀ a ∈ inorder c.whole, c.key < a → d.key ≤ a := by
  have hn := next_spec c
  rw [e] at hn
  change d.key :: d.after = c.after at hn
  have eq : inorder c.whole = c.before.reverse ++ c.key :: d.key :: d.after := by
    rw [cursor_inorder, hn]
  rw [Valid, eq] at h
  rw [eq]
  exact boundary _ _ _ _ h

theorem predecessor_is_greatest [LinearOrder α] (c d : Cursor α)
    (h : Valid c.whole) (e : (prev c).1 = some d) :
    d.key ∈ inorder c.whole ∧ d.key < c.key ∧
      ∀ a ∈ inorder c.whole, a < c.key → a ≤ d.key := by
  have hp := prev_spec c
  rw [e] at hp
  change d.key :: d.before = c.before at hp
  have eq : (inorder c.whole).reverse = c.after.reverse ++ c.key :: d.key :: d.before := by
    rw [cursor_inorder_reverse, hp]
  have hrev : (c.after.reverse ++ c.key :: d.key :: d.before).Pairwise (fun a b => b < a) := by
    rw [← eq, List.pairwise_reverse]
    exact h
  have H := @boundary αᵒᵈ _ c.key d.key c.after.reverse d.before hrev
  refine ⟨List.mem_reverse.mp (eq ▸ H.1), H.2.1, ?_⟩
  intro a ha hl
  exact H.2.2 a (eq ▸ List.mem_reverse.mpr ha) hl

/-- Exercise 12.2-9, left-child case. -/
theorem parent_of_left_leaf_is_least [LinearOrder α] (x y : α) (r : Tree α)
    (p : List (Frame α)) (h : Valid (plug (.node (.node .empty x .empty) y r) p)) :
    x < y ∧ ∀ z ∈ inorder (plug (.node (.node .empty x .empty) y r) p), x < z → y ≤ z := by
  let c : Cursor α := ⟨.empty, x, .empty, .fromLeft y r :: p⟩
  let d : Cursor α := ⟨.node .empty x .empty, y, r, p⟩
  exact (successor_is_least c d h rfl).2

/-- Exercise 12.2-9, right-child case. -/
theorem parent_of_right_leaf_is_greatest [LinearOrder α] (x y : α) (l : Tree α)
    (p : List (Frame α)) (h : Valid (plug (.node l y (.node .empty x .empty)) p)) :
    y < x ∧ ∀ z ∈ inorder (plug (.node l y (.node .empty x .empty)) p), z < x → z ≤ y := by
  let c : Cursor α := ⟨.empty, x, .empty, .fromRight l y :: p⟩
  let d : Cursor α := ⟨l, y, .node .empty x .empty, p⟩
  exact (predecessor_is_greatest c d h rfl).2

theorem next_height_bound (c : Cursor α) : (next c).2 ≤ height c.whole := by
  apply (Query.next_cost c).trans
  exact max_le (by have h := plug_height (.node c.left c.key c.right) c.parents
                   exact (Nat.le_add_left _ _).trans h)
    (by have h := plug_height (.node c.left c.key c.right) c.parents
        exact (Nat.le_add_right _ _).trans h)

theorem prev_height_bound (c : Cursor α) : (prev c).2 ≤ height c.whole := by
  apply (Query.prev_cost c).trans
  exact max_le (by have h := plug_height (.node c.left c.key c.right) c.parents
                   exact (Nat.le_add_left _ _).trans h)
    (by have h := plug_height (.node c.left c.key c.right) c.parents
        exact (Nat.le_add_right _ _).trans h)

def printSuccessors : ℕ → Option (Cursor α) → List α
  | 0, _ | _ + 1, none => []
  | k + 1, some c => c.key :: printSuccessors k (next c).1

theorem printSuccessors_spec (k : ℕ) (c : Option (Cursor α)) :
    printSuccessors k c = (forward c).take k := by
  induction k generalizing c with
  | zero => simp [printSuccessors]
  | succ k ih =>
    cases c with
    | none => simp [printSuccessors, forward]
    | some c => rw [printSuccessors, ih, next_spec]; rfl

theorem printInorderBySuccessor (t : Tree α) :
    printSuccessors (size t) (firstNode t).1 = inorder t := by
  rw [printSuccessors_spec, firstNode_spec, ← size_inorder, List.take_length]


def figureTree : Tree ℕ :=
  .node (.node (.node (.node .empty 2 .empty) 3 (.node .empty 4 .empty)) 6
      (.node .empty 7 (.node (.node .empty 9 .empty) 13 .empty))) 15
    (.node (.node .empty 17 .empty) 18 (.node .empty 20 .empty))

theorem figure_queries :
    Query.trace 13 figureTree = [15,6,7,13] ∧
    (firstNode figureTree).1.map Cursor.key = some 2 ∧
    (lastNode figureTree).1.map Cursor.key = some 20 ∧
    ((Query.search 15 figureTree []).1.bind fun c => (next c).1).map Cursor.key = some 17 ∧
    ((Query.search 13 figureTree []).1.bind fun c => (next c).1).map Cursor.key = some 15 := by decide

end CLRS.SearchTrees.Navigation
