import RedBlack.Core

namespace CLRS.RedBlack

/-- Pointer fields used by RB-TRANSPLANT. The sentinel has a writable parent
entry, so a deletion cursor at the sentinel still has an incoming edge. -/
structure PointerTree (Addr : Type*) where
  nil : Addr
  root : Addr
  parent : Addr → Addr
  left : Addr → Addr
  right : Addr → Addr

def PointerTree.transplant [DecidableEq Addr] (t : PointerTree Addr) (u v : Addr) :
    PointerTree Addr :=
  let p := t.parent u
  let next := if p = t.nil then { t with root := v }
    else if u = t.left p then { t with left := Function.update t.left p v }
    else { t with right := Function.update t.right p v }
  { next with parent := Function.update t.parent v p }

@[simp] theorem PointerTree.transplant_parent [DecidableEq Addr]
    (t : PointerTree Addr) (u v : Addr) :
    (t.transplant u v).parent v = t.parent u := by
  simp [transplant]

theorem PointerTree.transplant_parent_else [DecidableEq Addr]
    (t : PointerTree Addr) (u v a : Addr) (h : a ≠ v) :
    (t.transplant u v).parent a = t.parent a := by
  simp [transplant, Function.update_of_ne h]

theorem PointerTree.transplant_root [DecidableEq Addr]
    (t : PointerTree Addr) (u v : Addr) (h : t.parent u = t.nil) :
    (t.transplant u v).root = v ∧ (t.transplant u v).left = t.left ∧
    (t.transplant u v).right = t.right := by
  simp [transplant,h]

theorem PointerTree.transplant_left [DecidableEq Addr]
    (t : PointerTree Addr) (u v : Addr) (hp : t.parent u ≠ t.nil) (hu : u = t.left (t.parent u)) :
    (t.transplant u v).root = t.root ∧ (t.transplant u v).left (t.parent u) = v ∧
    (t.transplant u v).right = t.right := by
  simp only [transplant, if_neg hp, if_pos hu, Function.update_self, and_self]

theorem PointerTree.transplant_right [DecidableEq Addr]
    (t : PointerTree Addr) (u v : Addr) (hp : t.parent u ≠ t.nil) (hu : u ≠ t.left (t.parent u)) :
    (t.transplant u v).root = t.root ∧ (t.transplant u v).left = t.left ∧
    (t.transplant u v).right (t.parent u) = v := by
  simp only [transplant, if_neg hp, if_neg hu, Function.update_self, and_self]

theorem PointerTree.transplant_sentinel [DecidableEq Addr]
    (t : PointerTree Addr) (u : Addr) :
    (t.transplant u t.nil).parent t.nil = t.parent u :=
  t.transplant_parent u t.nil

end CLRS.RedBlack
