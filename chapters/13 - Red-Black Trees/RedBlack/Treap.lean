import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

namespace CLRS.RedBlack.Treap

abbrev Entry (κ π : Type*) := κ × π

inductive Tree (κ π : Type*) where
  | empty
  | node (l : Tree κ π) (x : Entry κ π) (r : Tree κ π)
  deriving Repr

def inorder : Tree κ π → List (Entry κ π)
  | .empty => []
  | .node l x r => inorder l ++ x :: inorder r

def height : Tree κ π → ℕ
  | .empty => 0
  | .node l _ r => max (height l) (height r) + 1

def size : Tree κ π → ℕ
  | .empty => 0
  | .node l _ r => size l + size r + 1

def Valid [LT κ] [LT π] : Tree κ π → Prop
  | .empty => True
  | .node l x r =>
    Valid l ∧ Valid r ∧
    (∀ a ∈ inorder l, a.1 < x.1) ∧ (∀ b ∈ inorder r, x.1 < b.1) ∧
    (∀ a ∈ inorder l, x.2 < a.2) ∧ (∀ b ∈ inorder r, x.2 < b.2)

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

omit [LinearOrder κ] [LinearOrder π] in
theorem mem_node {l r : Tree κ π} {x a : Entry κ π} :
    a ∈ inorder (.node l x r) ↔ a ∈ inorder l ∨ a = x ∨ a ∈ inorder r := by
  simp [inorder]

theorem root_min {l r : Tree κ π} {x a : Entry κ π}
    (h : Valid (.node l x r)) (hm : a ∈ inorder (.node l x r)) (ne : a ≠ x) :
    x.2 < a.2 := by
  rcases mem_node.mp hm with hm | eq | hm
  · exact h.2.2.2.2.1 a hm
  · exact (ne eq).elim
  · exact h.2.2.2.2.2 a hm

/-- A fixed set of items determines a unique treap. The heap requirement
selects the root and the BST requirement selects each subtree's set. -/
theorem unique (t u : Tree κ π) (ht : Valid t) (hu : Valid u)
    (same : ∀ a, a ∈ inorder t ↔ a ∈ inorder u) : t = u := by
  induction t generalizing u with
  | empty =>
    cases u with
    | empty => rfl
    | node a y b =>
      have no := (same y).mpr (mem_node.mpr (Or.inr (Or.inl rfl)))
      simp [inorder] at no
  | node l x r ihl ihr =>
    cases u with
    | empty =>
      have no := (same x).mp (mem_node.mpr (Or.inr (Or.inl rfl)))
      simp [inorder] at no
    | node a y b =>
      have r_eq : x = y := by
        by_contra ne
        have hxy := root_min ht ((same y).mpr (mem_node.mpr (Or.inr (Or.inl rfl)))) (Ne.symm ne)
        have hyx := root_min hu ((same x).mp (mem_node.mpr (Or.inr (Or.inl rfl)))) ne
        exact (lt_asymm hxy) hyx
      subst y
      have left_iff (s t : Tree κ π) (h : Valid (.node s x t)) (v : Entry κ π) :
          v ∈ inorder s ↔ v ∈ inorder (.node s x t) ∧ v.1 < x.1 := by
        constructor
        · intro hm
          exact ⟨mem_node.mpr (Or.inl hm), h.2.2.1 v hm⟩
        · rintro ⟨hm,hk⟩
          rcases mem_node.mp hm with hm | rfl | hm
          · exact hm
          · exact (lt_irrefl _ hk).elim
          · exact (lt_asymm hk (h.2.2.2.1 v hm)).elim
      have right_iff (s t : Tree κ π) (h : Valid (.node s x t)) (v : Entry κ π) :
          v ∈ inorder t ↔ v ∈ inorder (.node s x t) ∧ x.1 < v.1 := by
        constructor
        · intro hm
          exact ⟨mem_node.mpr (Or.inr (Or.inr hm)), h.2.2.2.1 v hm⟩
        · rintro ⟨hm,hk⟩
          rcases mem_node.mp hm with hm | rfl | hm
          · exact (lt_asymm hk (h.2.2.1 v hm)).elim
          · exact (lt_irrefl _ hk).elim
          · exact hm
      have leq := ihl a ht.1 hu.1 (fun v => by rw [left_iff l r ht, left_iff a b hu, same])
      have req := ihr b ht.2.1 hu.2.1 (fun v => by rw [right_iff l r ht, right_iff a b hu, same])
      rw [leq, req]

def bubbleLeft (l : Tree κ π) (x : Entry κ π) (r : Tree κ π) : Tree κ π × ℕ :=
  match l with
  | .empty => (.node l x r, 0)
  | .node a y b =>
    if y.2 < x.2 then (.node a y (.node b x r), 1) else (.node l x r, 0)

def bubbleRight (l : Tree κ π) (x : Entry κ π) (r : Tree κ π) : Tree κ π × ℕ :=
  match r with
  | .empty => (.node l x r, 0)
  | .node b y c =>
    if y.2 < x.2 then (.node (.node l x b) y c, 1) else (.node l x r, 0)

/-- Normal BST insertion, followed by rotations as the recursion returns.
The counters are key comparisons and rotations. -/
def insert (v : Entry κ π) : Tree κ π → Tree κ π × ℕ × ℕ
  | .empty => (.node .empty v .empty, 0, 0)
  | .node l x r =>
    if v.1 < x.1 then
      let inside := insert v l
      let fix := bubbleLeft inside.1 x r
      (fix.1, inside.2.1+1, inside.2.2+fix.2)
    else
      let inside := insert v r
      let fix := bubbleRight l x inside.1
      (fix.1, inside.2.1+1, inside.2.2+fix.2)

omit [LinearOrder κ] in
theorem bubbleLeft_inorder (l : Tree κ π) (x : Entry κ π) (r : Tree κ π) :
    inorder (bubbleLeft l x r).1 = inorder (.node l x r) := by
  cases l with
  | empty => rfl
  | node a y b =>
    by_cases h : y.2 < x.2 <;> simp [bubbleLeft, h, inorder, List.append_assoc]

omit [LinearOrder κ] in
theorem bubbleRight_inorder (l : Tree κ π) (x : Entry κ π) (r : Tree κ π) :
    inorder (bubbleRight l x r).1 = inorder (.node l x r) := by
  cases r with
  | empty => rfl
  | node b y c =>
    by_cases h : y.2 < x.2 <;> simp [bubbleRight, h, inorder, List.append_assoc]

theorem insert_items (v z : Entry κ π) (t : Tree κ π) :
    z ∈ inorder (insert v t).1 ↔ z = v ∨ z ∈ inorder t := by
  induction t with
  | empty => simp [insert, inorder]
  | node l x r hl hr =>
    by_cases h : v.1 < x.1
    · simp [insert, h, bubbleLeft_inorder, mem_node, hl, or_assoc]
    · simp [insert, h, bubbleRight_inorder, mem_node, hr, or_left_comm, or_comm]

omit [LinearOrder κ] in
theorem bubbleLeft_count (l : Tree κ π) (x : Entry κ π) (r : Tree κ π) :
    (bubbleLeft l x r).2 ≤ 1 := by
  cases l with
  | empty => simp [bubbleLeft]
  | node a y b => by_cases h : y.2 < x.2 <;> simp [bubbleLeft, h]

omit [LinearOrder κ] in
theorem bubbleRight_count (l : Tree κ π) (x : Entry κ π) (r : Tree κ π) :
    (bubbleRight l x r).2 ≤ 1 := by
  cases r with
  | empty => simp [bubbleRight]
  | node b y c => by_cases h : y.2 < x.2 <;> simp [bubbleRight, h]

theorem insert_work (v : Entry κ π) (t : Tree κ π) :
    (insert v t).2.2 ≤ (insert v t).2.1 ∧ (insert v t).2.1 ≤ height t := by
  induction t with
  | empty => simp [insert, height]
  | node l x r hl hr =>
    by_cases h : v.1 < x.1
    · simp only [insert, if_pos h, height]
      have hrot := bubbleLeft_count (insert v l).1 x r
      have hhigh := le_max_left (height l) (height r)
      omega
    · simp only [insert, if_neg h, height]
      have hrot := bubbleRight_count l x (insert v r).1
      have hhigh := le_max_right (height l) (height r)
      omega

end CLRS.RedBlack.Treap
