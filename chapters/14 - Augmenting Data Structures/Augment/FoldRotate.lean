import RedBlack.Rotations
import Mathlib.Algebra.Group.Basic

namespace CLRS.Augment.FoldRotate
open CLRS.RedBlack

section
variable {α β : Type*} [Monoid β] (atom : α → β)

/-- Ordered multiplication, using the identity only for the empty subtree. -/
def summary : CLRS.RedBlack.Tree α → β
  | .empty => 1
  | .node _ l x r => summary l * atom x * summary r

/-- Left rotation reuses the aggregate of the entire old subtree at its
new root. Only the aggregate of the old root requires multiplication. -/
def leftUpdate (a : β) (x : α) (b whole : β) : β × β :=
  (a * atom x * b, whole)

/-- Right rotation is the mirror. Operand order is still inorder. -/
def rightUpdate (b : β) (y : α) (c whole : β) : β × β :=
  (b * atom y * c, whole)

theorem left_exact (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    leftUpdate atom (summary atom a) x (summary atom b)
      (summary atom (.node c a x (.node d b y s))) =
    (summary atom (.node c a x b), summary atom (.node d (.node c a x b) y s)) := by
  simp [leftUpdate, summary, mul_assoc]

theorem right_exact (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    rightUpdate atom (summary atom b) y (summary atom s)
      (summary atom (.node c (.node d a x b) y s)) =
    (summary atom (.node c b y s), summary atom (.node d a x (.node c b y s))) := by
  simp [rightUpdate, summary, mul_assoc]

end

/-- In a semigroup with no identity, an optional cache supplies the empty case.
The nonempty combination is exactly the original operation. -/
def combine {β : Type*} (op : β → β → β) : Option β → Option β → Option β
  | none, r => r
  | l, none => l
  | some a, some b => some (op a b)

theorem combine_assoc {β : Type*} (op : β → β → β)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : Option β) :
    combine op (combine op a b) c = combine op a (combine op b c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, assoc]

def semigroupSummary {α β : Type*} (op : β → β → β) (atom : α → β) : CLRS.RedBlack.Tree α → Option β
  | .empty => none
  | .node _ l x r => combine op (combine op (semigroupSummary op atom l) (some (atom x))) (semigroupSummary op atom r)

theorem semigroup_left_exact {α β : Type*} (op : β → β → β) (atom : α → β)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    semigroupSummary op atom (.node c a x (.node d b y s)) =
      semigroupSummary op atom (.node d (.node c a x b) y s) := by
  simp [semigroupSummary, combine_assoc op assoc]

theorem size_left_update (c d : Color) (a b s : CLRS.RedBlack.Tree α) (x y : α) :
    (size a + size b + 1, size (.node c a x (.node d b y s))) =
    (size (.node c a x b), size (.node d (.node c a x b) y s)) := by
  simp [size]
  omega

end CLRS.Augment.FoldRotate
