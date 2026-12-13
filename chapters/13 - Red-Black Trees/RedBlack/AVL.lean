import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.List.Sort

namespace CLRS.RedBlack.AVL

inductive Tree (α : Type*) where
  | empty
  | node (left : Tree α) (key : α) (right : Tree α) (cached : ℕ)
  deriving Repr

def ht : Tree α → ℕ
  | .empty => 0
  | .node _ _ _ h => h

@[simp] theorem ht_node (l : Tree α) (x : α) (r : Tree α) (h : ℕ) :
    ht (.node l x r h) = h := rfl

def make (l : Tree α) (x : α) (r : Tree α) :=
  Tree.node l x r (max (ht l) (ht r) + 1)

@[simp] theorem ht_make (l : Tree α) (x : α) (r : Tree α) :
    ht (make l x r) = max (ht l) (ht r) + 1 := rfl

def size : Tree α → ℕ
  | .empty => 0
  | .node l _ r _ => size l + size r + 1

def keys : Tree α → List α
  | .empty => []
  | .node l x r _ => keys l ++ x :: keys r

@[simp] theorem keys_make (l : Tree α) (x : α) (r : Tree α) :
    keys (make l x r) = keys l ++ x :: keys r := rfl

def Balanced : Tree α → Prop
  | .empty => True
  | .node l _ r h => Balanced l ∧ Balanced r ∧ h = max (ht l) (ht r) + 1 ∧
      ht l ≤ ht r + 1 ∧ ht r ≤ ht l + 1

@[simp] theorem balanced_make (l : Tree α) (x : α) (r : Tree α) :
    Balanced (make l x r) ↔
      Balanced l ∧ Balanced r ∧ ht l ≤ ht r + 1 ∧ ht r ≤ ht l + 1 := by
  simp [Balanced, make]

def Valid [LT α] (t : Tree α) := Balanced t ∧ (keys t).Pairwise (· < ·)

def trueHeight : Tree α → ℕ
  | .empty => 0
  | .node l _ r _ => max (trueHeight l) (trueHeight r) + 1

theorem height_correct (t : Tree α) (h : Balanced t) : ht t = trueHeight t := by
  induction t with
  | empty => rfl
  | node l x r n il ir =>
    obtain ⟨hl,hr,hn,_,_⟩ := h
    simp only [ht, trueHeight]
    rw [hn, il hl, ir hr]

theorem fib_size (t : Tree α) (h : Balanced t) : Nat.fib (ht t) ≤ size t := by
  induction t with
  | empty => simp [ht, size]
  | node l x r n il ir =>
    obtain ⟨hl,hr,hn,h₁,h₂⟩ := h
    have ll := il hl
    have rr := ir hr
    change Nat.fib n ≤ size l + size r + 1
    rw [hn]
    by_cases c : ht l ≤ ht r
    · rw [max_eq_right c]
      cases he : ht r with
      | zero => simp
      | succ k =>
        rw [show k + 1 + 1 = k + 2 from rfl, Nat.fib_add_two]
        have kk : k ≤ ht l := by omega
        have := Nat.fib_mono kk
        rw [he] at rr
        omega
    · rw [max_eq_left (by omega)]
      cases he : ht l with
      | zero => omega
      | succ k =>
        rw [show k + 1 + 1 = k + 2 from rfl, Nat.fib_add_two]
        have kk : k ≤ ht r := by omega
        have := Nat.fib_mono kk
        rw [he] at ll
        omega

theorem exp_size (t : Tree α) (h : Balanced t) : 2^(ht t/2) ≤ size t + 1 := by
  induction t with
  | empty => simp [ht, size]
  | node l x r n il ir =>
    obtain ⟨hl,hr,hn,h₁,h₂⟩ := h
    change 2^(n/2) ≤ size l + size r + 1 + 1
    by_cases hn' : 2 ≤ n
    · have hL : (n-2)/2 ≤ ht l/2 := by omega
      have hR : (n-2)/2 ≤ ht r/2 := by omega
      have ll := (Nat.pow_le_pow_right (by decide : 0 < 2) hL).trans (il hl)
      have rr := (Nat.pow_le_pow_right (by decide : 0 < 2) hR).trans (ir hr)
      rw [show n/2 = (n-2)/2+1 by omega, pow_succ]
      omega
    · rw [show n/2 = 0 by omega, pow_zero]
      omega

theorem height_bound (t : Tree α) (h : Balanced t) :
    ht t ≤ 2 * Nat.log 2 (size t + 1) + 1 := by
  have b := Nat.le_log_of_pow_le (by decide : 1 < 2) (exp_size t h)
  omega

/-- Single or double right rotation, with cached height recomputation at
each changed node. The second component counts elementary rotations. -/
def balanceLeft (l : Tree α) (x : α) (r : Tree α) : Tree α × ℕ :=
  match l with
  | .empty => (make l x r, 0)
  | .node a y b _ =>
    if ht b ≤ ht a then (make a y (make b x r), 1)
    else match b with
    | .empty => (make l x r, 0)
    | .node c z d _ => (make (make a y c) z (make d x r), 2)

/-- Symmetric single or double left rotation. -/
def balanceRight (l : Tree α) (x : α) (r : Tree α) : Tree α × ℕ :=
  match r with
  | .empty => (make l x r, 0)
  | .node a y b _ =>
    if ht a ≤ ht b then (make (make l x a) y b, 1)
    else match a with
    | .empty => (make l x r, 0)
    | .node c z d _ => (make (make l x c) z (make d y b), 2)

def balance (l : Tree α) (x : α) (r : Tree α) : Tree α × ℕ :=
  if ht r + 1 < ht l then balanceLeft l x r
  else if ht l + 1 < ht r then balanceRight l x r
  else (make l x r, 0)

/-- If a subtree grew from a nonempty AVL tree without rotations, its new
root has children of unequal heights. This rules out the deletion-only
equal-height single rotation case during insertion. -/
def Unequal : Tree α → Prop
  | .empty => False
  | .node l _ r _ => ht l ≠ ht r

theorem left_spec (l : Tree α) (x : α) (r : Tree α)
    (bl : Balanced l) (br : Balanced r) (diff : ht l = ht r + 2) :
    let a := balanceLeft l x r
    Balanced a.1 ∧ keys a.1 = keys l ++ x :: keys r ∧
    1 ≤ a.2 ∧ a.2 ≤ 2 ∧ ht l ≤ ht a.1 ∧ ht a.1 ≤ ht l + 1 ∧
    (Unequal l → ht a.1 = ht l) := by
  cases l with
  | empty => simp [ht] at diff
  | node a y b H =>
    obtain ⟨ba,bb,hH,ab,ba'⟩ := bl
    simp only [ht_node] at hH ab ba' diff
    simp only [balanceLeft]
    split
    · rename_i bh
      simp only [balanced_make, keys_make, keys, ht_make, ht_node, Unequal]
      refine ⟨⟨ba, ⟨bb, br, by omega, by omega⟩, by omega, by omega⟩,
        by simp [List.append_assoc], by omega, by omega, by omega, by omega, ?_⟩
      intro ne
      omega
    · rename_i bh
      cases b with
      | empty => simp [ht] at bh
      | node c z d K =>
        obtain ⟨bc,bd,hK,cd,dc⟩ := bb
        change H = max (ht a) K + 1 at hH
        change ht a ≤ K + 1 at ab
        change K ≤ ht a + 1 at ba'
        change ¬ K ≤ ht a at bh
        simp only [balanced_make, keys_make, keys, ht_make, ht_node, Unequal]
        exact ⟨⟨⟨ba,bc,by omega,by omega⟩, ⟨bd,br,by omega,by omega⟩,by omega,by omega⟩,
          by simp [List.append_assoc], by omega, by omega, by omega, by omega, fun _ => by omega⟩

theorem right_spec (l : Tree α) (x : α) (r : Tree α)
    (bl : Balanced l) (br : Balanced r) (diff : ht r = ht l + 2) :
    let a := balanceRight l x r
    Balanced a.1 ∧ keys a.1 = keys l ++ x :: keys r ∧
    1 ≤ a.2 ∧ a.2 ≤ 2 ∧ ht r ≤ ht a.1 ∧ ht a.1 ≤ ht r + 1 ∧
    (Unequal r → ht a.1 = ht r) := by
  cases r with
  | empty => simp [ht] at diff
  | node a y b H =>
    obtain ⟨ba,bb,hH,ab,ba'⟩ := br
    simp only [ht_node] at hH ab ba' diff
    simp only [balanceRight]
    split
    · rename_i bh
      simp only [balanced_make, keys_make, keys, ht_make, ht_node, Unequal]
      refine ⟨⟨⟨bl, ba, by omega, by omega⟩, bb, by omega, by omega⟩,
        by simp [List.append_assoc], by omega, by omega, by omega, by omega, ?_⟩
      intro ne
      omega
    · rename_i bh
      cases a with
      | empty => simp [ht] at bh
      | node c z d K =>
        obtain ⟨bc,bd,hK,cd,dc⟩ := ba
        change H = max K (ht b) + 1 at hH
        change K ≤ ht b + 1 at ab
        change ht b ≤ K + 1 at ba'
        change ¬ K ≤ ht b at bh
        simp only [balanced_make, keys_make, keys, ht_make, ht_node, Unequal]
        exact ⟨⟨⟨bl,bc,by omega,by omega⟩, ⟨bd,bb,by omega,by omega⟩,by omega,by omega⟩,
          by simp [List.append_assoc], by omega, by omega, by omega, by omega, fun _ => by omega⟩

theorem balance_spec (l : Tree α) (x : α) (r : Tree α)
    (bl : Balanced l) (br : Balanced r) (d₁ : ht l ≤ ht r + 2) (d₂ : ht r ≤ ht l + 2) :
    let a := balance l x r
    Balanced a.1 ∧ keys a.1 = keys l ++ x :: keys r ∧ a.2 ≤ 2 := by
  unfold balance
  split
  · have h := left_spec l x r bl br (by omega)
    exact ⟨h.1,h.2.1,h.2.2.2.1⟩
  · split
    · have h := right_spec l x r bl br (by omega)
      exact ⟨h.1,h.2.1,h.2.2.2.1⟩
    · exact ⟨(balanced_make ..).mpr ⟨bl, br, by omega, by omega⟩, rfl, by omega⟩

end CLRS.RedBlack.AVL
