import SearchTrees.Core

namespace CLRS.SearchTrees

namespace Navigation

/-- A frame records the ancestor key and the sibling subtree, together with
which child was followed. The nearest ancestor appears first. -/
inductive Frame (α : Type*) where
  | fromLeft (key : α) (right : Tree α)
  | fromRight (left : Tree α) (key : α)
  deriving Repr

structure Cursor (α : Type*) where
  left : Tree α
  key : α
  right : Tree α
  parents : List (Frame α)
  deriving Repr

def future : List (Frame α) → List α
  | [] => []
  | .fromLeft x r :: p => x :: ((inorder r) ++ future p)
  | .fromRight _ _ :: p => future p

def past : List (Frame α) → List α
  | [] => []
  | .fromLeft _ _ :: p => past p
  | .fromRight l x :: p => x :: ((inorder l).reverse ++ past p)

def Cursor.after (c : Cursor α) := (inorder c.right) ++ future c.parents

def Cursor.before (c : Cursor α) := (inorder c.left).reverse ++ past c.parents

/-- Returns the leftmost node together with the number of child edges taken. -/
def leftmost : Tree α → α → Tree α → List (Frame α) → Cursor α × ℕ
  | .empty, x, r, p => (⟨.empty, x, r, p⟩, 0)
  | .node l y s, x, r, p =>
    let ans := leftmost l y s (.fromLeft x r :: p)
    (ans.1, ans.2 + 1)

/-- Returns the rightmost node together with the number of child edges taken. -/
def rightmost : Tree α → α → Tree α → List (Frame α) → Cursor α × ℕ
  | l, x, .empty, p => (⟨l, x, .empty, p⟩, 0)
  | l, x, .node s y r, p =>
    let ans := rightmost s y r (.fromRight l x :: p)
    (ans.1, ans.2 + 1)

def firstNode : Tree α → Option (Cursor α) × ℕ
  | .empty => (none, 0)
  | .node l x r => let ans := leftmost l x r []; (some ans.1, ans.2)

def lastNode : Tree α → Option (Cursor α) × ℕ
  | .empty => (none, 0)
  | .node l x r => let ans := rightmost l x r []; (some ans.1, ans.2)

def ascendNext : Tree α → List (Frame α) → Option (Cursor α) × ℕ
  | _, [] => (none, 0)
  | t, .fromLeft x r :: p => (some ⟨t, x, r, p⟩, 1)
  | t, .fromRight l x :: p =>
    let ans := ascendNext (.node l x t) p
    (ans.1, ans.2 + 1)

def ascendPrev : Tree α → List (Frame α) → Option (Cursor α) × ℕ
  | _, [] => (none, 0)
  | t, .fromRight l x :: p => (some ⟨l, x, t, p⟩, 1)
  | t, .fromLeft x r :: p =>
    let ans := ascendPrev (.node t x r) p
    (ans.1, ans.2 + 1)

def next (c : Cursor α) : Option (Cursor α) × ℕ :=
  match c.right with
  | .empty => ascendNext (.node c.left c.key .empty) c.parents
  | .node l x r =>
    let ans := leftmost l x r (.fromRight c.left c.key :: c.parents)
    (some ans.1, ans.2 + 1)

def prev (c : Cursor α) : Option (Cursor α) × ℕ :=
  match c.left with
  | .empty => ascendPrev (.node .empty c.key c.right) c.parents
  | .node l x r =>
    let ans := rightmost l x r (.fromLeft c.key c.right :: c.parents)
    (some ans.1, ans.2 + 1)

def forward : Option (Cursor α) → List α
  | none => []
  | some c => c.key :: c.after

def backward : Option (Cursor α) → List α
  | none => []
  | some c => c.key :: c.before

theorem leftmost_spec (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    forward (some (leftmost l x r p).1) = (inorder (Tree.node l x r)) ++ future p := by
  induction l generalizing x r p with
  | empty => simp [leftmost, forward, Cursor.after, inorder]
  | node l y s ih _ =>
    simpa [leftmost, inorder, future, List.append_assoc] using ih y s (.fromLeft x r :: p)

theorem rightmost_spec (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    backward (some (rightmost l x r p).1) = (inorder (Tree.node l x r)).reverse ++ past p := by
  induction r generalizing l x p with
  | empty => simp [rightmost, backward, Cursor.before, inorder, List.reverse_append]
  | node s y r _ ih =>
    simpa [rightmost, inorder, past, List.reverse_append, List.append_assoc, List.reverse_cons]
      using ih s y (.fromRight l x :: p)

theorem firstNode_spec (t : Tree α) : forward (firstNode t).1 = (inorder t) := by
  cases t with
  | empty => rfl
  | node l x r => simpa [firstNode, future] using leftmost_spec l x r []

theorem lastNode_spec (t : Tree α) : backward (lastNode t).1 = (inorder t).reverse := by
  cases t with
  | empty => rfl
  | node l x r => simpa [lastNode, past] using rightmost_spec l x r []

theorem ascendNext_spec (t : Tree α) (p : List (Frame α)) :
    forward (ascendNext t p).1 = future p := by
  induction p generalizing t with
  | nil => rfl
  | cons f p ih =>
    cases f with
    | fromLeft x r => rfl
    | fromRight l x => exact ih (.node l x t)

theorem ascendPrev_spec (t : Tree α) (p : List (Frame α)) :
    backward (ascendPrev t p).1 = past p := by
  induction p generalizing t with
  | nil => rfl
  | cons f p ih =>
    cases f with
    | fromLeft x r => exact ih (.node t x r)
    | fromRight l x => rfl

theorem next_spec (c : Cursor α) : forward (next c).1 = c.after := by
  cases c with
  | mk l x r p =>
    cases r with
    | empty => exact ascendNext_spec (.node l x .empty) p
    | node a y b => exact leftmost_spec a y b (.fromRight l x :: p)

theorem prev_spec (c : Cursor α) : backward (prev c).1 = c.before := by
  cases c with
  | mk l x r p =>
    cases l with
    | empty => exact ascendPrev_spec (.node .empty x r) p
    | node a y b => exact rightmost_spec a y b (.fromLeft x r :: p)

/-- The ascent crosses right-child edges up to the nearest left-child edge.
The resulting key is independent of the sibling subtrees along that prefix. -/
def nextAncestor : List (Frame α) → Option α
  | [] => none
  | .fromLeft x _ :: _ => some x
  | .fromRight _ _ :: p => nextAncestor p

theorem ascendNext_key (t : Tree α) (p : List (Frame α)) :
    (ascendNext t p).1.map Cursor.key = nextAncestor p := by
  induction p generalizing t with
  | nil => rfl
  | cons f p ih =>
    cases f with
    | fromLeft x r => rfl
    | fromRight l x => exact ih (.node l x t)

theorem next_empty_right (l : Tree α) (x : α) (p : List (Frame α)) :
    (next ⟨l, x, .empty, p⟩).1.map Cursor.key = nextAncestor p :=
  ascendNext_key (.node l x .empty) p

theorem next_leaf_left (x : α) (p : List (Frame α)) (y : α) (r : Tree α) :
    (next ⟨.empty, x, .empty, .fromLeft y r :: p⟩).1.map Cursor.key = some y := rfl

theorem prev_leaf_right (x : α) (p : List (Frame α)) (l : Tree α) (y : α) :
    (prev ⟨.empty, x, .empty, .fromRight l y :: p⟩).1.map Cursor.key = some y := rfl

theorem leftmost_empty_left (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    (leftmost l x r p).1.left = .empty := by
  induction l generalizing x r p with
  | empty => rfl
  | node l y s ih _ => exact ih y s (.fromLeft x r :: p)

theorem rightmost_empty_right (l : Tree α) (x : α) (r : Tree α) (p : List (Frame α)) :
    (rightmost l x r p).1.right = .empty := by
  induction r generalizing l x p with
  | empty => rfl
  | node s y r _ ih => exact ih s y (.fromRight l x :: p)

theorem successor_no_left (c : Cursor α) (l : Tree α) (x : α) (r : Tree α)
    (h : c.right = .node l x r) (result : Cursor α) (hr : (next c).1 = some result) :
    result.left = .empty := by
  have eq : (leftmost l x r (.fromRight c.left c.key :: c.parents)).1 = result := by
    simpa [next, h] using hr
  rw [← eq]
  exact leftmost_empty_left _ _ _ _

theorem predecessor_no_right (c : Cursor α) (l : Tree α) (x : α) (r : Tree α)
    (h : c.left = .node l x r) (result : Cursor α) (hr : (prev c).1 = some result) :
    result.right = .empty := by
  have eq : (rightmost l x r (.fromLeft c.key c.right :: c.parents)).1 = result := by
    simpa [prev, h] using hr
  rw [← eq]
  exact rightmost_empty_right _ _ _ _

end Navigation
end CLRS.SearchTrees
