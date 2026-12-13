import RedBlack.TreapIndicator

namespace CLRS.RedBlack.Treap

variable {κ π : Type*}

def mirror : Tree κ π → Tree κ π
  | .empty => .empty
  | .node l x r => .node (mirror r) x (mirror l)

theorem mirror_inorder (t : Tree κ π) : inorder (mirror t) = (inorder t).reverse := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [mirror, inorder, hl, hr, List.reverse_append, List.append_assoc]

theorem mirror_spine (t : Tree κ π) : rightSpine (mirror t) = leftSpine t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [mirror, rightSpine, leftSpine, hl]

variable [LinearOrder κ] [LinearOrder π]

theorem mirror_valid {t : Tree κ π} (h : Valid t) :
    @Valid κᵒᵈ π _ _ (mirror t) := by
  induction t with
  | empty => trivial
  | node l x r hl hr =>
    refine ⟨hr h.2.1, hl h.1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact h.2.2.2.1 z (List.mem_reverse.mp (mirror_inorder r ▸ hz))
    · intro z hz
      exact h.2.2.1 z (List.mem_reverse.mp (mirror_inorder l ▸ hz))
    · intro z hz
      exact h.2.2.2.2.2 z (List.mem_reverse.mp (mirror_inorder r ▸ hz))
    · intro z hz
      exact h.2.2.2.2.1 z (List.mem_reverse.mp (mirror_inorder l ▸ hz))

/-- The list of nodes on the left spine of the selected key's right branch.
It is the same walk as rightOfLeft with the child directions reversed. -/
def leftOfRight (k : κ) (t : Tree κ π) : List (Entry κ π) :=
  @rightOfLeft κᵒᵈ π _ k (mirror t)

theorem left_of_right_iff {t : Tree κ π} (h : Valid t) {x y : Entry κ π}
    (hx : x ∈ inorder t) (hy : y ∈ inorder t) :
    y ∈ leftOfRight x.1 t ↔
      x.2 < y.2 ∧ x.1 < y.1 ∧ ∀ z ∈ inorder t, z.1 < y.1 → x.1 < z.1 → y.2 < z.2 := by
  have hx' : x ∈ inorder (mirror t) := by simpa [mirror_inorder] using hx
  have hy' : y ∈ inorder (mirror t) := by simpa [mirror_inorder] using hy
  simpa only [leftOfRight, mirror_inorder, List.mem_reverse] using
    (@right_of_left_iff κᵒᵈ π _ _ (mirror t) (mirror_valid h) x y hx' hy')

omit [LinearOrder π] in
theorem spineSum_lists (k : κ) (t : Tree κ π) :
    spineSum k t = (rightOfLeft k t).length + (leftOfRight k t).length := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    by_cases atRoot : k = x.1
    · simp [spineSum, rightOfLeft, leftOfRight, mirror, atRoot, rightItems_length, mirror_spine]
    · by_cases goLeft : k < x.1
      · have normal : ¬ x.1 < k := not_lt_of_gt goLeft
        have goRight : ¬ (@LT.lt κᵒᵈ (inferInstanceAs (LinearOrder κᵒᵈ)).toLT k x.1) := normal
        simp [spineSum, rightOfLeft, leftOfRight, mirror, atRoot, goLeft, goRight] at *
        exact hl
      · have normal : x.1 < k := lt_of_le_of_ne (le_of_not_gt goLeft) (Ne.symm atRoot)
        have goRight : (@LT.lt κᵒᵈ (inferInstanceAs (LinearOrder κᵒᵈ)).toLT k x.1) := normal
        simp [spineSum, rightOfLeft, leftOfRight, mirror, atRoot, goLeft, goRight] at *
        exact hr

end CLRS.RedBlack.Treap
