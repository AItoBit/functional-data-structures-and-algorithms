import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

namespace CLRS.SearchTrees

inductive Tree (α : Type*) where
  | empty
  | node (l : Tree α) (key : α) (r : Tree α)
  deriving Repr

def inorder : Tree α → List α
  | .empty => []
  | .node l x r => inorder l ++ x :: inorder r

def size : Tree α → ℕ
  | .empty => 0
  | .node l _ r => size l + size r + 1

/-- Number of internal nodes on a longest branch. -/
def height : Tree α → ℕ
  | .empty => 0
  | .node l _ r => max (height l) (height r) + 1

def Valid [LT α] (t : Tree α) : Prop := (inorder t).Pairwise (· < ·)

theorem size_inorder (t : Tree α) : (inorder t).length = size t := by
  induction t with
  | empty => rfl
  | node l x r ihl ihr => simp [inorder, size, ihl, ihr]; omega

theorem valid_node [LinearOrder α] (l : Tree α) (x : α) (r : Tree α) :
    Valid (.node l x r) ↔ Valid l ∧ Valid r ∧
      (∀ a ∈ inorder l, a < x) ∧ (∀ b ∈ inorder r, x < b) := by
  simp only [Valid, inorder, List.pairwise_append, List.pairwise_cons, List.mem_cons]
  constructor
  · intro ⟨hl, ⟨hx, hr⟩, cross⟩
    exact ⟨hl, hr, fun a ha => cross a ha x (Or.inl rfl), hx⟩
  · intro ⟨hl, hr, hx, hy⟩
    exact ⟨hl, ⟨hy, hr⟩, fun a ha b hb => hb.elim (fun e => e ▸ hx a ha)
      (fun hb => (hx a ha).trans (hy b hb))⟩

end CLRS.SearchTrees
