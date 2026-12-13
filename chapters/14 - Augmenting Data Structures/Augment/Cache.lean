import RedBlack.Core

namespace CLRS.Augment

open CLRS.RedBlack (Color)

structure Spec (α β : Type*) where
  nil : β
  combine : β → α → β → β

inductive Tree (α β : Type*) where
  | empty
  | node (c : Color) (l : Tree α β) (key : α) (r : Tree α β) (cached : β)
  deriving Repr

def summary (s : Spec α β) : Tree α β → β
  | .empty => s.nil
  | .node _ _ _ _ value => value

def forget : Tree α β → RedBlack.Tree α
  | .empty => .empty
  | .node c l x r _ => .node c (forget l) x (forget r)

def color : Tree α β → Color
  | .empty => .black
  | .node c _ _ _ _ => c

def Consistent (s : Spec α β) : Tree α β → Prop
  | .empty => True
  | .node _ l x r cached =>
    Consistent s l ∧ Consistent s r ∧ cached = s.combine (summary s l) x (summary s r)

def mk (s : Spec α β) (c : Color) (l : Tree α β) (x : α) (r : Tree α β) : Tree α β :=
  .node c l x r (s.combine (summary s l) x (summary s r))

def rebuild (s : Spec α β) : RedBlack.Tree α → Tree α β
  | .empty => .empty
  | .node c l x r => mk s c (rebuild s l) x (rebuild s r)

def fold (s : Spec α β) : RedBlack.Tree α → β
  | .empty => s.nil
  | .node _ l x r => s.combine (fold s l) x (fold s r)

def Meets (s : Spec α β) (t : Tree α β) (u : RedBlack.Tree α) :=
  Consistent s t ∧ forget t = u

@[simp] theorem forget_mk (s : Spec α β) (c : Color) (l : Tree α β) (x : α) (r : Tree α β) :
    forget (mk s c l x r) = .node c (forget l) x (forget r) := rfl

@[simp] theorem consistent_mk (s : Spec α β) (c : Color) (l : Tree α β) (x : α) (r : Tree α β) :
    Consistent s (mk s c l x r) ↔ Consistent s l ∧ Consistent s r := by
  simp [mk, Consistent]

@[simp] theorem summary_mk (s : Spec α β) (c : Color) (l : Tree α β) (x : α) (r : Tree α β) :
    summary s (mk s c l x r) = s.combine (summary s l) x (summary s r) := rfl

@[simp] theorem forget_color (t : Tree α β) : RedBlack.color (forget t) = color t := by
  cases t <;> rfl

theorem summary_fold {s : Spec α β} {t : Tree α β} (h : Consistent s t) :
    summary s t = fold s (forget t) := by
  induction t with
  | empty => rfl
  | node c l x r b il ir => exact h.2.2.trans (by simp [forget, fold, il h.1, ir h.2.1])

theorem rebuild_spec (s : Spec α β) (t : RedBlack.Tree α) : Meets s (rebuild s t) t := by
  induction t with
  | empty => exact ⟨trivial,rfl⟩
  | node c l x r il ir => exact ⟨(consistent_mk ..).mpr ⟨il.1,ir.1⟩, by simp [rebuild, il.2, ir.2]⟩

@[simp] theorem rebuild_forget {s : Spec α β} {t : Tree α β} (h : Consistent s t) :
    rebuild s (forget t) = t := by
  induction t with
  | empty => rfl
  | node c l x r v il ir =>
    simp [rebuild, forget, mk, il h.1, ir h.2.1, h.2.2]

def paint (c : Color) : Tree α β → Tree α β
  | .empty => .empty
  | .node _ l x r v => .node c l x r v

@[simp] theorem paint_consistent (s : Spec α β) (t : Tree α β) (c : Color) :
    Consistent s (paint c t) ↔ Consistent s t := by cases t <;> rfl

theorem mk_meets (s : Spec α β) (c : Color) (x : α) {l r : Tree α β}
    {a b : RedBlack.Tree α} (hl : Meets s l a) (hr : Meets s r b) :
    Meets s (mk s c l x r) (.node c a x b) :=
  ⟨(consistent_mk ..).mpr ⟨hl.1,hr.1⟩, by simp [hl.2, hr.2]⟩

end CLRS.Augment
