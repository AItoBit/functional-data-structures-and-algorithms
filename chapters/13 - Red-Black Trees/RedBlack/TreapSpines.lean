import RedBlack.TreapValidity

namespace CLRS.RedBlack.Treap

variable {κ π : Type*}

def leftSpine : Tree κ π → ℕ
  | .empty => 0
  | .node l _ _ => leftSpine l + 1

def rightSpine : Tree κ π → ℕ
  | .empty => 0
  | .node _ _ r => rightSpine r + 1

/-- At the found node, count the right spine of its left branch and the left
spine of its right branch. An absent key has no such spines. -/
def spineSum [LinearOrder κ] (k : κ) : Tree κ π → ℕ
  | .empty => 0
  | .node l x r =>
    if k = x.1 then rightSpine l + leftSpine r
    else if k < x.1 then spineSum k l else spineSum k r

variable [LinearOrder κ] [LinearOrder π]

theorem bubbleLeft_spine (l r : Tree κ π) (x v : Entry κ π)
    (key : v.1 < x.1)
    (root : ∀ a y b, l = .node a y b → y.2 < x.2 → y = v) :
    spineSum v.1 (bubbleLeft l x r).1 = spineSum v.1 l + (bubbleLeft l x r).2 := by
  cases l with
  | empty => simp [bubbleLeft, spineSum, key, key.ne]
  | node a y b =>
    by_cases rot : y.2 < x.2
    · have eq := root a y b rfl rot
      subst y
      simp [bubbleLeft, rot, spineSum, leftSpine, Nat.add_assoc]
    · simp [bubbleLeft, rot, spineSum, key, key.ne]

theorem bubbleRight_spine (l r : Tree κ π) (x v : Entry κ π)
    (key : x.1 < v.1)
    (root : ∀ a y b, r = .node a y b → y.2 < x.2 → y = v) :
    spineSum v.1 (bubbleRight l x r).1 = spineSum v.1 r + (bubbleRight l x r).2 := by
  cases r with
  | empty => simp [bubbleRight, spineSum, key.ne', not_lt_of_gt key]
  | node b y c =>
    by_cases rot : y.2 < x.2
    · have eq := root b y c rfl rot
      subst y
      simp [bubbleRight, rot, spineSum, rightSpine, Nat.add_assoc, Nat.add_left_comm]; omega
    · simp [bubbleRight, rot, spineSum, key.ne', not_lt_of_gt key]

theorem promoted_is_inserted (t : Tree κ π) (x v : Entry κ π)
    (p : ∀ z ∈ inorder t, x.2 < z.2)
    (l : Tree κ π) (y : Entry κ π) (r : Tree κ π)
    (root : (insert v t).1 = .node l y r) (below : y.2 < x.2) : y = v := by
  have hm : y ∈ inorder (insert v t).1 := by rw [root]; exact mem_node.mpr (Or.inr (Or.inl rfl))
  rcases (insert_items v y t).mp hm with eq | old
  · exact eq
  · exact (lt_asymm below (p y old)).elim

/-- Problem 13-4(e), the rotation count is exactly the sum of the two
post-insertion spine lengths at the inserted key. -/
theorem rotations_spines (v : Entry κ π) (t : Tree κ π) (h : Valid t)
    (fresh : ∀ z ∈ inorder t, v.1 ≠ z.1) :
    (insert v t).2.2 = spineSum v.1 (insert v t).1 := by
  induction t with
  | empty => simp [insert, spineSum, leftSpine, rightSpine]
  | node l x r il ir =>
    by_cases key : v.1 < x.1
    · simp only [insert, if_pos key]
      rw [bubbleLeft_spine _ _ _ _ key (promoted_is_inserted l x v h.2.2.2.2.1)]
      rw [il h.1 (fun z hz => fresh z (mem_node.mpr (Or.inl hz)))]
    · have k : x.1 < v.1 := lt_of_le_of_ne (le_of_not_gt key)
          (Ne.symm (fresh x (mem_node.mpr (Or.inr (Or.inl rfl)))))
      simp only [insert, if_neg key]
      rw [bubbleRight_spine _ _ _ _ k (promoted_is_inserted r x v h.2.2.2.2.2)]
      rw [ir h.2.1 (fun z hz => fresh z (mem_node.mpr (Or.inr (Or.inr hz))))]

end CLRS.RedBlack.Treap
