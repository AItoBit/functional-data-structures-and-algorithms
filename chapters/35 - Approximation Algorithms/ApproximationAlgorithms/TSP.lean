import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Linarith

namespace CLRS.ApproximationAlgorithms.TSP
open scoped List

/-- Rooted trees represented by attaching a child as the last child of an
existing root. The root is retained on the left. -/
inductive Tree (V : Type)
  | leaf (v : V)
  | attach (t child : Tree V)

def Tree.root : Tree V → V
  | .leaf v => v
  | .attach t _ => t.root

def Tree.body : Tree V → List V
  | .leaf _ => []
  | .attach l r => l.body ++ r.root :: r.body

def Tree.preorder (t : Tree V) : List V := t.root :: t.body

/-- The executable preorder emits one vertex per leaf and avoids repeated list append. -/
def Tree.preorderAcc : Tree V → Bool → List V → List V
  | .leaf v, keepRoot, rest => if keepRoot then v :: rest else rest
  | .attach l r, keepRoot, rest => l.preorderAcc keepRoot (r.preorderAcc true rest)

def Tree.preorderLinear (t : Tree V) : List V := t.preorderAcc true []

theorem Tree.preorderAcc_eq (t : Tree V) (keepRoot : Bool) (rest : List V) :
    t.preorderAcc keepRoot rest = (if keepRoot then t.preorder else t.body) ++ rest := by
  induction t generalizing keepRoot rest with
  | leaf => cases keepRoot <;> rfl
  | attach l r il ir =>
    rw [Tree.preorderAcc,il,ir]
    cases keepRoot <;> simp [Tree.preorder,Tree.root,Tree.body,List.append_assoc]

@[simp] theorem Tree.preorderLinear_eq (t : Tree V) : t.preorderLinear = t.preorder := by
  simp [Tree.preorderLinear,Tree.preorderAcc_eq]

def Tree.preorderWork : Tree V → ℕ
  | .leaf _ => 1
  | .attach l r => l.preorderWork + r.preorderWork + 1

theorem Tree.preorderWork_eq (t : Tree V) : t.preorderWork + 1 = 2*t.preorder.length := by
  induction t with
  | leaf => rfl
  | attach l r il ir =>
    simp only [Tree.preorderWork,Tree.preorder,Tree.root,Tree.body,List.length_append,List.length_cons] at *
    omega

def Tree.doubled : Tree V → List V
  | .leaf _ => []
  | .attach l r => l.doubled ++ l.root :: r.root :: (r.doubled ++ [r.root])

def Tour (r : V) (xs : List V) : Prop :=
  (r :: xs).Nodup ∧ ∀ v, v ∈ r :: xs

def Tree.Spanning (t : Tree V) : Prop := Tour t.root t.body

section Cost

variable {V R : Type} [AddMonoid R]

def via (c : V → V → R) (u v : V) : List V → R
  | [] => c u v
  | x :: xs => c u x + via c x v xs

def openPath (c : V → V → R) (u : V) : List V → R
  | [] => 0
  | x :: xs => c u x + openPath c x xs

def Tree.cost (c : V → V → R) : Tree V → R
  | .leaf _ => 0
  | .attach l r => l.cost c + (c l.root r.root + r.cost c)

theorem via_split (c : V → V → R) (u v w : V) (a b : List V) :
    via c u v (a ++ w :: b) = via c u w a + via c w v b := by
  induction a generalizing u with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append,via,ih,add_assoc]

end Cost

def PathTree (r : V) : List V → Tree V
  | [] => .leaf r
  | x :: xs => .attach (.leaf r) (PathTree x xs)

@[simp] theorem pathTree_root (r : V) (xs : List V) : (PathTree r xs).root = r := by
  cases xs <;> rfl

@[simp] theorem pathTree_body (r : V) (xs : List V) : (PathTree r xs).body = xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => simp [PathTree,Tree.body,ih]

theorem pathTree_cost {R : Type} [AddMonoid R] (c : V → V → R) (r : V) (xs : List V) :
    (PathTree r xs).cost c = openPath c r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => simp [PathTree,Tree.cost,Tree.root,pathTree_root,openPath,ih]

theorem preorder_sublist_doubled (t : Tree V) : t.body <+ t.doubled := by
  induction t with
  | leaf => simp [Tree.body,Tree.doubled]
  | attach l r hl hr =>
    have h : r.body <+ r.doubled ++ [r.root] := List.sublist_append_of_sublist_left hr
    exact hl.append ((h.cons₂ _).cons _)

section Metric

variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def Triangle (c : V → V → R) : Prop := ∀ u v w, c u w ≤ c u v + c v w

def MetricCost (c : V → V → R) : Prop :=
  (∀ v, c v v = 0) ∧ (∀ u v, c u v = c v u) ∧ Triangle c

theorem metric_nonneg {c : V → V → R} (h : MetricCost c) (u v : V) : 0 ≤ c u v := by
  have b := h.2.2 u v u
  rw [h.1 u,h.2.1 v u] at b
  linarith

theorem direct_le_via {c : V → V → R} (h : Triangle c) (a b : V) (xs : List V) :
    c a b ≤ via c a b xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (h a x b).trans (add_le_add_left (ih x) (c a x))

theorem via_sublist {c : V → V → R} (h : Triangle c) (a b : V)
    {xs ys : List V} (s : xs <+ ys) : via c a b xs ≤ via c a b ys := by
  induction s generalizing a with
  | slnil => rfl
  | @cons l₁ l₂ x ss ih =>
    refine (ih a).trans ?_
    cases l₂ with
    | nil => exact h a x b
    | cons y ys =>
      simp only [via]
      linarith [h a x y]
  | cons₂ x s ih => exact add_le_add_left (ih x) _

theorem full_walk_cost (c : V → V → R) (h : MetricCost c) (t : Tree V) :
    via c t.root t.root t.doubled = 2*t.cost c := by
  induction t with
  | leaf v => simp [Tree.root,Tree.doubled,Tree.cost,via,h.1]
  | attach l r il ir =>
    simp only [Tree.root,Tree.doubled,Tree.cost]
    rw [via_split c l.root l.root l.root l.doubled (r.root :: (r.doubled ++ [r.root]))]
    simp only [via] at ⊢
    rw [show [r.root] = r.root :: [] by rfl,via_split,il,ir]
    simp only [via]
    linarith [h.2.1 r.root l.root]

theorem shortcut_bound (c : V → V → R) (h : MetricCost c) (t : Tree V) :
    via c t.root t.root t.body ≤ 2*t.cost c := by
  exact (via_sublist h.2.2 _ _ (preorder_sublist_doubled t)).trans (full_walk_cost c h t).le

theorem openPath_le_tour (c : V → V → R) (h : ∀ u v, 0 ≤ c u v) (u v : V) (xs : List V) :
    openPath c u xs ≤ via c u v xs := by
  induction xs generalizing u with
  | nil => exact h _ _
  | cons x xs ih => exact add_le_add_left (ih x) _

/-- The MST condition exposes the exact optimization guarantee needed from the
spanning-tree routine. Deleting the closing edge of any comparison tour then
supplies a competitor to the MST. -/
def MinimalTree (c : V → V → R) (t : Tree V) : Prop :=
  t.Spanning ∧ ∀ s : Tree V, s.Spanning → t.cost c ≤ s.cost c

theorem metric_two_approx (c : V → V → R) (h : MetricCost c) (t : Tree V)
    (mst : MinimalTree c t) {r : V} {xs : List V} (tour : Tour r xs) :
    Tour t.root t.body ∧ via c t.root t.root t.body ≤ 2*via c r r xs := by
  have path : (PathTree r xs).Spanning := by simpa [Tree.Spanning] using tour
  have b := mst.2 _ path
  rw [pathTree_cost] at b
  have low := b.trans (openPath_le_tour c (metric_nonneg h) r r xs)
  exact ⟨mst.1,(shortcut_bound c h t).trans (mul_le_mul_of_nonneg_left low (by norm_num))⟩

end Metric
end CLRS.ApproximationAlgorithms.TSP
