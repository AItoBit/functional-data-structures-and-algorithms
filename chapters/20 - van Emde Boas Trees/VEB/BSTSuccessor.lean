import Mathlib.Data.List.Sort

namespace CLRS.VEB.BSTSuccessor

inductive Tree (α : Type)
  | empty
  | node (left : Tree α) (key : α) (right : Tree α)

def keys : Tree α → List α
  | .empty => []
  | .node a k b => keys a ++ k :: keys b

/-- Return the strict successor even when the query key is absent. -/
def successor [LinearOrder α] (x : α) : Tree α → Option α
  | .empty => none
  | .node a k b =>
    if x < k then (successor x a).or (some k) else successor x b

theorem successor_eq [LinearOrder α] (x : α) (t : Tree α)
    (ord : (keys t).Pairwise (· < ·)) :
    successor x t = ((keys t).filter fun y => decide (x < y)).head? := by
  induction t with
  | empty => rfl
  | node a k b ia ib =>
    simp only [keys, List.pairwise_append, List.pairwise_cons] at ord
    obtain ⟨left,⟨above,right⟩,cross⟩ := ord
    by_cases h : x < k
    · simp [successor,keys,h,ia left]
    · have hleft : ((keys a).filter fun y => decide (x < y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hb
        exact h ((of_decide_eq_true hb).trans (cross _ hy k (by simp)))
      simp [successor,keys,h,hleft,ib right]

end CLRS.VEB.BSTSuccessor
