import SearchTrees.Core
import Mathlib.Data.List.Perm.Basic

namespace CLRS.SearchTrees.Update

variable {α : Type*} [LinearOrder α]

/-- Insert at the first vacant leaf. Equal keys follow the right link. -/
def insert (x : α) : Tree α → Tree α
  | .empty => .node .empty x .empty
  | .node l y r =>
    if x < y then .node (insert x l) y r
    else .node l y (insert x r)

def insertCost (x : α) : Tree α → ℕ
  | .empty => 0
  | .node l y r => 1 + (if x < y then insertCost x l else insertCost x r)

theorem size_insert (x : α) (t : Tree α) :
    size (insert x t) = size t + 1 := by
  induction t with
  | empty => rfl
  | node l y r il ir =>
      by_cases h : x < y <;> simp [insert, h, size, il, ir] <;> omega

theorem mem_insert (x y : α) (t : Tree α) :
    y ∈ inorder (insert x t) ↔ y = x ∨ y ∈ inorder t := by
  induction t with
  | empty => simp [insert, inorder]
  | node l z r il ir =>
      by_cases h : x < z <;> simp [insert, h, inorder, il, ir] <;> aesop

theorem insert_perm (x : α) (t : Tree α) :
    (inorder (insert x t)).Perm (x :: inorder t) := by
  induction t with
  | empty => simp [insert, inorder]
  | node l y r il ir =>
    by_cases h : x < y
    · simpa [insert, h, inorder] using il.append_right (y :: inorder r)
    · simp only [insert, h, if_false, inorder]
      have hmove : (inorder l ++ y :: x :: inorder r).Perm
          (x :: (inorder l ++ y :: inorder r)) := by
        simpa [List.append_assoc] using
          (List.perm_middle (a := x) (l₁ := inorder l ++ [y]) (l₂ := inorder r))
      exact ((ir.cons y).append_left _).trans hmove

theorem insert_cost_le_height (x : α) (t : Tree α) :
    insertCost x t ≤ height t := by
  induction t with
  | empty => simp [insertCost]
  | node l y r il ir =>
    by_cases h : x < y <;> simp [insertCost, h, height] <;> omega

def searchNodes (x : α) : Tree α → ℕ
  | .empty => 0
  | .node l y r =>
      if x = y then 1
      else 1 + (if x < y then searchNodes x l else searchNodes x r)

theorem search_at_insertion (x : α) (t : Tree α) (fresh : x ∉ inorder t) :
    searchNodes x (insert x t) = insertCost x t + 1 := by
  induction t with
  | empty => simp [searchNodes, insert, insertCost]
  | node l y r il ir =>
    simp only [inorder, List.mem_append, List.mem_cons, not_or] at fresh
    by_cases h : x < y <;>
      simp [insert, searchNodes, insertCost, h, fresh.2.1, il fresh.1, ir fresh.2.2, Nat.add_assoc]

theorem moveSearch (x : α) (l : Tree α) (y : α) (r : Tree α)
    (ht : Valid (.node l y r)) (found : x ∈ inorder (.node l y r)) (different : x ≠ y) :
    (x < y → x ∈ inorder l) ∧ (¬ x < y → x ∈ inorder r) := by
  obtain ⟨hl, hr, lo, hi⟩ := (valid_node l y r).mp ht
  simp only [inorder, List.mem_append, List.mem_cons] at found
  exact ⟨fun h => found.elim id fun e => e.elim (fun q => (different q).elim)
    (fun q => (h.asymm (hi x q)).elim),
    fun h => found.elim (fun q => (h (lo x q)).elim) fun e =>
       e.elim (fun q => (different q).elim) id⟩

theorem insert_valid (x : α) (t : Tree α) (h : Valid t) (fresh : x ∉ inorder t) :
    Valid (insert x t) := by
  induction t with
  | empty => simp [Valid, insert, inorder]
  | node l y r il ir =>
    obtain ⟨hl, hr, lo, hi⟩ := (valid_node l y r).mp h
    simp only [inorder, List.mem_append, List.mem_cons, not_or] at fresh
    by_cases q : x < y
    · simp only [insert, q, if_true, valid_node]
      exact ⟨il hl fresh.1, hr, fun a ha =>
        ((mem_insert x a l).mp ha).elim (fun e => e ▸ q) (lo a), hi⟩
    · have hxy : y < x := lt_of_le_of_ne (le_of_not_gt q) (Ne.symm fresh.2.1)
      simp only [insert, q, if_false, valid_node]
      exact ⟨hl, ir hr fresh.2.2, lo, fun a ha =>
        ((mem_insert x a r).mp ha).elim (fun e => e ▸ hxy) (hi a)⟩

/-- A later insertion of another key cannot alter an existing successful path. -/
theorem search_stable (x z : α) (t : Tree α) (found : x ∈ inorder t)
    (ht : Valid t) : searchNodes x (insert z t) = searchNodes x t := by
  induction t with
  | empty => simp [inorder] at found
  | node l y r il ir =>
    by_cases e : x = y
    · by_cases h : z < y <;> simp [insert, searchNodes, h, e]
    · have sides := moveSearch x l y r ht found e
      have hv := (valid_node l y r).mp ht
      by_cases h : z < y <;> by_cases q : x < y
      · simp [insert, searchNodes, h, e, q, il (sides.1 q) hv.1]
      · simp [insert, searchNodes, h, e, q]
      · simp [insert, searchNodes, h, e, q]
      · simp [insert, searchNodes, h, e, q, ir (sides.2 q) hv.2.1]

/-- Remove the first inorder node, returning its key and the residual tree. -/
def extractMin : Tree α → Option (α × Tree α)
  | .empty => none
  | .node .empty x r => some (x,r)
  | .node (.node a y b) x r =>
      (extractMin (.node a y b)).map fun (z,l) => (z,.node l x r)

def extractMax : Tree α → Option (α × Tree α)
  | .empty => none
  | .node l x .empty => some (x,l)
  | .node l x (.node a y b) =>
      (extractMax (.node a y b)).map fun (z,r) => (z,.node l x r)

omit [LinearOrder α] in
theorem extractMin_spec (t : Tree α) :
    match extractMin t with
    | none => t = .empty
    | some (x,r) => inorder t = x :: inorder r := by
  induction t with
  | empty => rfl
  | node l y r ih _ =>
    cases l with
    | empty => simp [extractMin, inorder]
    | node a z b =>
      cases h : extractMin (.node a z b) with
      | none => simp [h] at ih
      | some p =>
        rcases p with ⟨x,l'⟩
        simp [h] at ih
        simp only [extractMin, h]
        change inorder (.node a z b) ++ y :: inorder r =
          x :: (inorder l' ++ y :: inorder r)
        rw [ih]
        rfl

omit [LinearOrder α] in
theorem extractMax_spec (t : Tree α) :
    match extractMax t with
    | none => t = .empty
    | some (x,l) => inorder t = inorder l ++ [x] := by
  induction t with
  | empty => rfl
  | node l y r _ ih =>
    cases r with
    | empty => simp [extractMax, inorder]
    | node a z b =>
      cases h : extractMax (.node a z b) with
      | none => simp [h] at ih
      | some p =>
        rcases p with ⟨x,r'⟩
        simp [h] at ih
        simp only [extractMax, h]
        change inorder l ++ y :: inorder (.node a z b) =
          (inorder l ++ y :: inorder r') ++ [x]
        rw [ih]
        simp [List.append_assoc]

/-- The deletion tie-breaker selects the extremum of the adjacent subtree. -/
inductive Replacement where
  | successor | predecessor
  deriving DecidableEq

def join (side : Replacement) (l r : Tree α) : Tree α :=
  match l, r with
  | .empty, _ => r
  | _, .empty => l
  | .node a x b, .node c y d =>
    match side with
    | .successor => (extractMin (.node c y d)).elim l fun (z,r') => .node l z r'
    | .predecessor => (extractMax (.node a x b)).elim r fun (z,l') => .node l' z r

omit [LinearOrder α] in
theorem inorder_join (side : Replacement) (l r : Tree α) :
    inorder (join side l r) = inorder l ++ inorder r := by
  cases l with
  | empty => simp [join, inorder]
  | node a x b =>
    cases r with
    | empty => simp [join, inorder]
    | node c y d =>
      cases side with
      | successor =>
        have h := extractMin_spec (.node c y d)
        cases e : extractMin (.node c y d) with
        | none => simp [e] at h
        | some p =>
          rcases p with ⟨z,u⟩
          simp only [e] at h
          simp only [join, e, Option.elim, inorder]
          simp only [inorder] at h
          rw [h]
      | predecessor =>
        have h := extractMax_spec (.node a x b)
        cases e : extractMax (.node a x b) with
        | none => simp [e] at h
        | some p =>
          rcases p with ⟨z,u⟩
          simp only [e] at h
          simp only [join, e, Option.elim, inorder]
          simp only [inorder] at h
          rw [h]
          simp [List.append_assoc]

def delete (side : Replacement) (x : α) : Tree α → Tree α
  | .empty => .empty
  | .node l y r =>
    if x < y then .node (delete side x l) y r
    else if y < x then .node l y (delete side x r)
    else join side l r

def minCost : Tree α → ℕ
  | .empty => 0
  | .node l _ _ => 1 + minCost l

def maxCost : Tree α → ℕ
  | .empty => 0
  | .node _ _ r => 1 + maxCost r

omit [LinearOrder α] in
theorem minCost_bound (t : Tree α) : minCost t ≤ height t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [minCost, height]; omega

omit [LinearOrder α] in
theorem maxCost_bound (t : Tree α) : maxCost t ≤ height t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [maxCost, height]; omega

def joinCost (side : Replacement) : Tree α → Tree α → ℕ
  | .empty, _ | _, .empty => 0
  | .node a x b, .node c y d =>
    match side with
    | .successor => minCost (.node c y d)
    | .predecessor => maxCost (.node a x b)

omit [LinearOrder α] in
theorem joinCost_bound (side : Replacement) (l r : Tree α) :
    joinCost side l r ≤ max (height l) (height r) := by
  cases l with
  | empty => simp [joinCost]
  | node a x b =>
    cases r with
    | empty => simp [joinCost]
    | node c y d =>
      cases side with
      | successor => exact (minCost_bound _).trans (le_max_right _ _)
      | predecessor => exact (maxCost_bound _).trans (le_max_left _ _)

def deleteCost (side : Replacement) (x : α) : Tree α → ℕ
  | .empty => 0
  | .node l y r =>
    1 + if x < y then deleteCost side x l
      else if y < x then deleteCost side x r
      else joinCost side l r

theorem delete_cost_le_height (side : Replacement) (x : α) (t : Tree α) :
    deleteCost side x t ≤ height t := by
  induction t with
  | empty => rfl
  | node l y r il ir =>
      have hj := joinCost_bound side l r
      rw [deleteCost, height]
      split
      · omega
      · split <;> omega

theorem inorder_delete (side : Replacement) (x : α) (t : Tree α) (h : Valid t) :
    inorder (delete side x t) = (inorder t).erase x := by
  induction t with
  | empty => rfl
  | node l y r il ir =>
    obtain ⟨hl, hr, lo, hi⟩ := (valid_node l y r).mp h
    rcases lt_trichotomy x y with q | rfl | q
    · have hn : x ∉ y :: inorder r := by
        intro e
        rcases List.mem_cons.mp e with e | e
        · exact q.ne e
        · exact q.asymm (hi x e)
      by_cases found : x ∈ inorder l
      · rw [delete, if_pos q, inorder, inorder, il hl, List.erase_append_left _ found]
      · rw [delete, if_pos q, inorder, inorder, il hl, List.erase_append_right _ found]
        rw [List.erase_of_not_mem found, List.erase_of_not_mem hn]
    · have hn : x ∉ inorder l := fun e => lt_irrefl x (lo x e)
      rw [delete, if_neg (lt_irrefl x), if_neg (lt_irrefl x), inorder_join,
        inorder, List.erase_append_right _ hn, List.erase_cons_head]
    · have hn : x ∉ inorder l := fun e => q.asymm (lo x e)
      rw [delete, if_neg (not_lt_of_gt q), if_pos q, inorder, inorder, ir hr,
        List.erase_append_right _ hn, List.erase_cons_tail (by simpa using q.ne)]

theorem delete_valid (side : Replacement) (x : α) (t : Tree α) (h : Valid t) :
    Valid (delete side x t) := by
  unfold Valid
  rw [inorder_delete side x t h]
  exact h.sublist List.erase_sublist

/-- Fair deletion is deterministic given the coin supplied by the caller. -/
def fairDelete (takeSuccessor : Bool) (x : α) (t : Tree α) : Tree α :=
  delete (if takeSuccessor then .successor else .predecessor) x t

theorem delete_not_commutative :
    let t : Tree ℕ := .node .empty 1
      (.node (.node .empty 2 .empty) 3 (.node (.node .empty 4 .empty) 5 .empty))
    delete .successor 2 (delete .successor 3 t) ≠
      delete .successor 3 (delete .successor 2 t) := by
  dsimp only
  intro h
  change Tree.node (.empty : Tree ℕ) 1 (.node .empty 4 (.node .empty 5 .empty)) =
    Tree.node .empty 1 (.node (.node .empty 4 .empty) 5 .empty) at h
  simp only [Tree.node.injEq] at h
  omega

end CLRS.SearchTrees.Update
