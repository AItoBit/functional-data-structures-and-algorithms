import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Nat

namespace CLRS.RedBlack

inductive Color where
  | red | black
  deriving DecidableEq, Repr

inductive Tree (α : Type*) where
  | empty
  | node (c : Color) (l : Tree α) (key : α) (r : Tree α)
  deriving Repr

def color : Tree α → Color
  | .empty => .black
  | .node c _ _ _ => c

def inorder : Tree α → List α
  | .empty => []
  | .node _ l x r => inorder l ++ x :: inorder r

def size : Tree α → ℕ
  | .empty => 0
  | .node _ l _ r => size l + size r + 1

/-- Height counts edges from the root to the deepest sentinel. -/
def height : Tree α → ℕ
  | .empty => 0
  | .node _ l _ r => max (height l) (height r) + 1

/-- The index counts black internal nodes on any branch including its root.
For a black nonempty root this equals CLRS black-height, which excludes
the root and includes the final sentinel. -/
inductive Balanced : Tree α → ℕ → Prop where
  | empty : Balanced .empty 0
  | red : Balanced l n → Balanced r n → color l = .black → color r = .black →
      Balanced (.node .red l x r) n
  | black : Balanced l n → Balanced r n → Balanced (.node .black l x r) (n+1)

def Valid [LT α] (t : Tree α) :=
  (inorder t).Pairwise (· < ·) ∧ color t = .black ∧ ∃ n, Balanced t n

theorem size_inorder (t : Tree α) : (inorder t).length = size t := by
  induction t with
  | empty => rfl
  | node c l x r ihl ihr => simp [inorder, size, ihl, ihr]; omega

theorem balanced_unique {t : Tree α} {n m : ℕ} (a : Balanced t n) (b : Balanced t m) : n = m := by
  induction a generalizing m with
  | empty => cases b; rfl
  | red _ _ _ _ ih _ => cases b with | red bl _ _ _ => exact ih bl
  | black _ _ ih _ => cases b with | black bl _ => exact congrArg (· + 1) (ih bl)

theorem black_height_le_height {t : Tree α} {n : ℕ} (a : Balanced t n) : n ≤ height t := by
  induction a with
  | empty => simp [height]
  | red _ _ _ _ ih _ => exact ih.trans ((le_max_left ..).trans (Nat.le_succ _))
  | black _ _ ih _ => exact Nat.succ_le_succ (ih.trans (le_max_left ..))

theorem height_black_bound {t : Tree α} {n : ℕ} (a : Balanced t n) :
    height t ≤ 2*n + (if color t = .red then 1 else 0) := by
  induction a with
  | empty => simp [height, color]
  | red _ _ hl hr ihl ihr =>
    simp [hl] at ihl
    simp [hr] at ihr
    simp only [height, color, if_true]
    omega
  | black _ _ ihl ihr =>
    simp only [height, color, Color.noConfusion, if_false, Nat.add_zero]
    split at ihl <;> split at ihr <;> omega

theorem min_size {t : Tree α} {n : ℕ} (a : Balanced t n) : 2^n ≤ size t + 1 := by
  induction a with
  | empty => simp [size]
  | red _ _ _ _ ihl ihr => simp only [size]; omega
  | black _ _ ihl ihr => simp only [size, pow_succ]; omega

theorem height_bound [LT α] {t : Tree α} (h : Valid t) :
    height t ≤ 2 * Nat.log 2 (size t + 1) := by
  obtain ⟨hb, n, hn⟩ := h.2
  have hh := height_black_bound hn
  simp [hb] at hh
  have hn' := Nat.le_log_of_pow_le (by decide : 1 < 2) (min_size hn)
  omega

end CLRS.RedBlack
