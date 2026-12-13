import Augment.OrderStatistics

namespace CLRS.Augment.OrderStatistics.SubtreeRanks

open CLRS.RedBlack (Color)
variable {α : Type*}

def rootRank : CLRS.RedBlack.Tree α → ℕ
  | .empty => 0
  | .node _ l _ _ => CLRS.RedBlack.size l + 1

/-- In a left rotation, the old root keeps its left subtree. The new
root's local rank is the sum of the two old local ranks. -/
def rotateLeftRanks (localRoot localRight : ℕ) : ℕ × ℕ :=
  (localRoot, localRoot + localRight)

/-- Right rotation is the inverse formula. The old left child is
promoted and the old root subtracts the left child's local rank. -/
def rotateRightRanks (localLeft localRoot : ℕ) : ℕ × ℕ :=
  (localLeft, localRoot - localLeft)

theorem rotate_left_exact (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    rotateLeftRanks (rootRank (.node c a x (.node d b y s)))
      (rootRank (.node d b y s)) =
      (rootRank (.node c a x b), rootRank (.node d (.node c a x b) y s)) := by
  simp only [rotateLeftRanks, rootRank, CLRS.RedBlack.size, Prod.mk.injEq, true_and]
  omega

theorem rotate_right_exact (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    rotateRightRanks (rootRank (.node d a x b))
      (rootRank (.node c (.node d a x b) y s)) =
      (rootRank (.node d a x (.node c b y s)), rootRank (.node c b y s)) := by
  simp only [rotateRightRanks, rootRank, CLRS.RedBlack.size, Prod.mk.injEq, true_and]
  omega

def insertUpdate (wentLeft : Bool) (atRoot : ℕ) : ℕ :=
  if wentLeft then atRoot+1 else atRoot

def eraseUpdate (wentLeft : Bool) (atRoot : ℕ) : ℕ :=
  if wentLeft then atRoot-1 else atRoot

theorem insert_left_exact (c : Color) (l l' r : CLRS.RedBlack.Tree α) (x : α)
    (grows : CLRS.RedBlack.size l' = CLRS.RedBlack.size l + 1) :
    insertUpdate true (rootRank (.node c l x r)) = rootRank (.node c l' x r) := by
  simp [insertUpdate, rootRank, grows]

theorem erase_left_exact (c : Color) (l l' r : CLRS.RedBlack.Tree α) (x : α)
    (shrinks : CLRS.RedBlack.size l = CLRS.RedBlack.size l' + 1) :
    eraseUpdate true (rootRank (.node c l x r)) = rootRank (.node c l' x r) := by
  simp [eraseUpdate, rootRank, shrinks]

theorem right_update_exact (c : Color) (l r r' : CLRS.RedBlack.Tree α) (x : α) :
    insertUpdate false (rootRank (.node c l x r)) = rootRank (.node c l x r') ∧
    eraseUpdate false (rootRank (.node c l x r)) = rootRank (.node c l x r') := ⟨rfl,rfl⟩

/-- The new node at a deleted root has the original root's local rank
when it comes from the right subtree and inherits the old left subtree. -/
theorem successor_splice (c d : Color) (l r r' : CLRS.RedBlack.Tree α) (x y : α) :
    rootRank (.node c l x r) = rootRank (.node d l y r') := rfl

theorem leaf_rank (c : Color) (x : α) : rootRank (.node c .empty x .empty) = 1 := rfl

end CLRS.Augment.OrderStatistics.SubtreeRanks
