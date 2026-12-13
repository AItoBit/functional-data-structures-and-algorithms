import RedBlack.TreapValidity

namespace CLRS.RedBlack.Treap

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

/-- Ordinary BST insertion ignores priorities. -/
def plain (v : Entry κ π) : Tree κ π → Tree κ π
  | .empty => .node .empty v .empty
  | .node l x r =>
    if v.1 < x.1 then .node (plain v l) x r else .node l x (plain v r)

omit [LinearOrder π] in
theorem plain_items (v z : Entry κ π) (t : Tree κ π) :
    z ∈ inorder (plain v t) ↔ z = v ∨ z ∈ inorder t := by
  induction t with
  | empty => simp [plain, inorder]
  | node l x r hl hr =>
    by_cases h : v.1 < x.1
    · simp [plain, h, mem_node, hl, or_assoc]
    · simp [plain, h, mem_node, hr, or_left_comm, or_comm]

theorem plain_valid (v : Entry κ π) (t : Tree κ π) (h : Valid t)
    (fresh : ∀ a ∈ inorder t, v.1 ≠ a.1)
    (higher : ∀ a ∈ inorder t, a.2 < v.2) : Valid (plain v t) := by
  induction t with
  | empty => simp [plain, Valid, inorder]
  | node l x r hl hr =>
    have root : x ∈ inorder (.node l x r) := mem_node.mpr (Or.inr (Or.inl rfl))
    have left (a) (ha : a ∈ inorder l) : a ∈ inorder (.node l x r) := mem_node.mpr (Or.inl ha)
    have right (a) (ha : a ∈ inorder r) : a ∈ inorder (.node l x r) := mem_node.mpr (Or.inr (Or.inr ha))
    by_cases hlt : v.1 < x.1
    · simp only [plain, if_pos hlt]
      refine ⟨hl h.1 (fun a ha => fresh a (left a ha)) (fun a ha => higher a (left a ha)),
        h.2.1, ?_, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
      · intro a ha
        rcases (plain_items v a l).mp ha with rfl | ha
        · exact hlt
        · exact h.2.2.1 a ha
      · intro a ha
        rcases (plain_items v a l).mp ha with rfl | ha
        · exact higher _ root
        · exact h.2.2.2.2.1 a ha
    · simp only [plain, if_neg hlt]
      refine ⟨h.1, hr h.2.1 (fun a ha => fresh a (right a ha)) (fun a ha => higher a (right a ha)),
        h.2.2.1, ?_, h.2.2.2.2.1, ?_⟩
      · intro a ha
        rcases (plain_items v a r).mp ha with rfl | ha
        · exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (fresh _ root))
        · exact h.2.2.2.1 a ha
      · intro a ha
        rcases (plain_items v a r).mp ha with rfl | ha
        · exact higher _ root
        · exact h.2.2.2.2.2 a ha

def build (put : Entry κ π → Tree κ π → Tree κ π) (t : Tree κ π) (xs : List (Entry κ π)) :
    Tree κ π := xs.foldl (fun u v => put v u) t

omit [LinearOrder κ] [LinearOrder π] in
theorem build_items (put : Entry κ π → Tree κ π → Tree κ π)
    (spec : ∀ v z t, z ∈ inorder (put v t) ↔ z = v ∨ z ∈ inorder t)
    (t : Tree κ π) (xs : List (Entry κ π)) (z : Entry κ π) :
    z ∈ inorder (build put t xs) ↔ z ∈ inorder t ∨ z ∈ xs := by
  induction xs generalizing t with
  | nil => simp [build]
  | cons v xs ih =>
    rw [show build put t (v::xs) = build put (put v t) xs from rfl, ih, spec]
    simp [or_left_comm, or_assoc, or_comm]

theorem plain_build_valid (t : Tree κ π) (xs : List (Entry κ π))
    (h : Valid t)
    (keys : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (ordered : xs.Pairwise (fun a b => a.2 < b.2))
    (fresh : ∀ v ∈ xs, ∀ a ∈ inorder t, v.1 ≠ a.1 ∧ a.2 < v.2) :
    Valid (build plain t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons v xs ih =>
    have hf := fresh v (List.mem_cons_self ..)
    apply ih (plain v t) (plain_valid v t h (fun a ha => (hf a ha).1) (fun a ha => (hf a ha).2))
      keys.tail ordered.tail
    intro w hw a ha
    rcases (plain_items v a t).mp ha with rfl | ha
    · exact ⟨Ne.symm ((List.pairwise_cons.mp keys).1 w hw),
        (List.pairwise_cons.mp ordered).1 w hw⟩
    · exact fresh w (List.mem_cons_of_mem _ hw) a ha

theorem rotating_build_valid (t : Tree κ π) (xs : List (Entry κ π))
    (h : Valid t)
    (keys : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (priorities : xs.Pairwise (fun a b => a.2 ≠ b.2))
    (fresh : ∀ v ∈ xs, ∀ a ∈ inorder t, v.1 ≠ a.1 ∧ v.2 ≠ a.2) :
    Valid (build (fun v t => (insert v t).1) t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons v xs ih =>
    have hf := fresh v (List.mem_cons_self ..)
    exact ih (insert v t).1 (insert_valid v t h (fun a ha => (hf a ha).1) (fun a ha => (hf a ha).2))
      keys.tail priorities.tail (fun w hw a ha => by
        rcases (insert_items v a t).mp ha with rfl | ha
        · exact ⟨Ne.symm ((List.pairwise_cons.mp keys).1 w hw),
            Ne.symm ((List.pairwise_cons.mp priorities).1 w hw)⟩
        · exact fresh w (List.mem_cons_of_mem _ hw) a ha)

/-- For fixed distinct keys and priorities, rotating insertions in any arrival
order give the ordinary BST corresponding to increasing priority order. -/
theorem priority_order (arrival sorted : List (Entry κ π))
    (same : ∀ a, a ∈ arrival ↔ a ∈ sorted)
    (ka : arrival.Pairwise (fun a b => a.1 ≠ b.1))
    (pa : arrival.Pairwise (fun a b => a.2 ≠ b.2))
    (ks : sorted.Pairwise (fun a b => a.1 ≠ b.1))
    (ordered : sorted.Pairwise (fun a b => a.2 < b.2)) :
    build (fun v t => (insert v t).1) .empty arrival = build plain .empty sorted := by
  apply unique
  · exact rotating_build_valid .empty arrival trivial ka pa (by simp [inorder])
  · exact plain_build_valid .empty sorted trivial ks ordered (by simp [inorder])
  · intro a
    rw [build_items _ insert_items, build_items _ plain_items]
    simpa [inorder] using same a

end CLRS.RedBlack.Treap
