import Elementary.ListHeap
import Elementary.ListSplice

/-! # Comparisons among lists

Singly linked lists have a head and forward links. Doubly linked lists have a
head, tail and backward links as with a circular sentinel. A delete or neighbor
query is supplied with its node. Sorted insertion receives a fresh key without
its position. Each visited node, relink and header access takes bounded work.
-/
namespace CLRS.Elementary.ListCosts

variable {α : Type*} [LinearOrder α]

/-- Search to the matching key. In sorted lists, stop at the first larger key. -/
def search (sorted : Bool) (x : α) : List α → Bool × ℕ
  | [] => (false, 0)
  | y :: ys =>
    if x = y then (true, 1)
    else if sorted && decide (x < y) then (false, 1)
    else let (found, work) := search sorted x ys; (found, work + 1)

theorem search_correct (sorted : Bool) (x : α) (xs : List α)
    (h : sorted = true → xs.Pairwise (· ≤ ·)) :
    (search sorted x xs).1 = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [search]
  | cons y ys ih =>
    by_cases he : x = y
    · simp [search, he]
    · by_cases hb : (sorted && decide (x < y)) = true
      · obtain ⟨hb, hxy⟩ := Bool.and_eq_true_iff.mp hb
        have hn : x ∉ ys := fun hx =>
          (not_le_of_gt (of_decide_eq_true hxy)) ((List.pairwise_cons.mp (h hb)).1 x hx)
        simp [search, he, hb, hxy, hn]
      · simp [search, he, hb, ih (fun hb => (h hb).tail)]

theorem search_bound (sorted : Bool) (x : α) (xs : List α) :
    (search sorted x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [search]
  | cons y ys ih =>
    by_cases he : x = y
    · simp [search, he]
    · by_cases hb : (sorted && decide (x < y)) = true
      · simp [search, he, hb]
      · simp [search, he, hb, ih]

theorem search_worst (sorted : Bool) (x : α) (xs : List α) (h : ∀ y ∈ xs, y < x) :
    (search sorted x xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    simp [search, ne_of_gt hy, not_lt_of_gt hy, ih (fun y hy => h y (by simp [hy]))]

/-- Follow forward links, carrying the address of the previous node. -/
def predecessorLinear (x : α) (prev : Option α := none) : List α → Option α × ℕ
  | [] => (none, 0)
  | y :: ys =>
    if y = x then (prev, 1)
    else let (pred, work) := predecessorLinear x (some y) ys; (pred, work + 1)

theorem predecessor_at (x : α) (prev : Option α) (before rest : List α) (h : x ∉ before) :
    predecessorLinear x prev (before ++ x :: rest) =
      (before.getLast?.or prev, before.length + 1) := by
  induction before generalizing prev with
  | nil => simp [predecessorLinear]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp [predecessorLinear, Ne.symm h.1, ih (some y) h.2, List.getLast?_cons]

theorem predecessor_bound (x : α) (prev : Option α) (xs : List α) :
    (predecessorLinear x prev xs).2 ≤ xs.length := by
  induction xs generalizing prev with
  | nil => simp [predecessorLinear]
  | cons y ys ih => by_cases h : y = x <;> simp [predecessorLinear, h, ih]

/-- Starting at the head, locate the link to a supplied node, erase it, and
charge every visited node. The same algorithm works in both key orders. -/
def deleteLinear (x : α) : List α → List α × ℕ
  | [] => ([], 0)
  | y :: ys =>
    if y = x then (ys, 1)
    else let (rest, work) := deleteLinear x ys; (y :: rest, work + 1)

theorem deleteLinear_correct (x : α) (xs : List α) :
    (deleteLinear x xs).1 = xs.erase x ∧ (deleteLinear x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [deleteLinear]
  | cons y ys ih => by_cases h : y = x <;> simp [deleteLinear, h, ih.1, ih.2, List.erase_cons]

theorem deleteLinear_at_tail (x : α) (xs : List α) (h : x ∉ xs) :
    (deleteLinear x (xs ++ [x])).2 = xs.length + 1 := by
  induction xs with
  | nil => simp [deleteLinear]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp [deleteLinear, Ne.symm h.1, ih h.2, Nat.add_assoc]

/-- The order neighbors of a key in an unsorted list use the best eligible key
found by a scan. At most two comparisons per input key suffice. -/
def unorderedSuccessor (x : α) (xs : List α) :=
  ((xs.filter (fun y => decide (x < y))).min?, xs.length + ((xs.filter (fun y => decide (x < y))).length - 1))

def unorderedPredecessor (x : α) (xs : List α) :=
  @unorderedSuccessor αᵒᵈ _ x xs

theorem unordered_neighbors_work (x : α) (xs : List α) :
    xs.length ≤ (unorderedSuccessor x xs).2 + 1 ∧
      (unorderedSuccessor x xs).2 ≤ 2 * xs.length ∧
    xs.length ≤ (unorderedPredecessor x xs).2 + 1 ∧
      (unorderedPredecessor x xs).2 ≤ 2 * xs.length := by
  unfold unorderedPredecessor unorderedSuccessor
  have h₁ := List.length_filter_le (fun y : α => decide (x < y)) xs
  have h₂ := List.length_filter_le (fun y : α => decide (y < x)) xs
  change xs.length ≤ xs.length + ((xs.filter fun y => decide (x < y)).length - 1) + 1 ∧
    xs.length + ((xs.filter fun y => decide (x < y)).length - 1) ≤ 2 * xs.length ∧
    xs.length ≤ xs.length + ((xs.filter fun y => decide (y < x)).length - 1) + 1 ∧
    xs.length + ((xs.filter fun y => decide (y < x)).length - 1) ≤ 2 * xs.length
  omega

theorem unordered_successor_correct (x y : α) (xs : List α) :
    (unorderedSuccessor x xs).1 = some y ↔
      y ∈ xs ∧ x < y ∧ ∀ z ∈ xs, x < z → y ≤ z := by
  let eligible := xs.filter (fun z => decide (x < z))
  change eligible.min? = some y ↔ _
  have hmin : ∀ a b c : α, a ≤ min b c ↔ a ≤ b ∧ a ≤ c := by
    intro a b c
    rcases le_total b c with h | h
    · rw [min_eq_left h]
      exact ⟨fun ha => ⟨ha, ha.trans h⟩, And.left⟩
    · rw [min_eq_right h]
      exact ⟨fun ha => ⟨ha.trans h, ha⟩, And.right⟩
  rw [List.min?_eq_some_iff (fun _ => le_rfl)
    (fun a b => (le_total a b).elim (fun h => Or.inl (min_eq_left h)) (fun h => Or.inr (min_eq_right h))) hmin (fun a b _ _ h₁ h₂ => le_antisymm h₁ h₂)]
  simp only [eligible, List.mem_filter, decide_eq_true_eq]
  aesop

theorem unordered_predecessor_correct (x y : α) (xs : List α) :
    (unorderedPredecessor x xs).1 = some y ↔
      y ∈ xs ∧ y < x ∧ ∀ z ∈ xs, z < x → z ≤ y :=
  @unordered_successor_correct αᵒᵈ _ x y xs

/-- A supplied node on a sorted list can follow its forward link immediately. -/
theorem ordered_successor {before rest : List α} {x y : α}
    (hs : (before ++ x :: rest).Pairwise (· < ·)) (hy : rest.head? = some y) :
    x < y ∧ y ∈ before ++ x :: rest ∧ ∀ z ∈ before ++ x :: rest, x < z → y ≤ z := by
  have hr := List.pairwise_append.mp hs
  have hx := List.pairwise_cons.mp hr.2.1
  cases rest with
  | nil => simp at hy
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst a
    refine ⟨hx.1 y (by simp), by simp, fun z hz hzx => ?_⟩
    rcases List.mem_append.mp hz with hb | hz
    · exact (not_lt_of_gt (hr.2.2 z hb x (by simp)) hzx).elim
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (lt_irrefl _ hzx).elim
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hx.2).1 z hz)

theorem ordered_predecessor {before rest : List α} {x y : α}
    (hs : (before ++ x :: rest).Pairwise (· < ·)) (hy : before.getLast? = some y) :
    y < x ∧ y ∈ before ++ x :: rest ∧ ∀ z ∈ before ++ x :: rest, z < x → z ≤ y := by
  have hr : (rest.reverse ++ x :: before.reverse).Pairwise (fun a b : α => b < a) := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using List.pairwise_reverse.mpr hs
  have hh : before.reverse.head? = some y := by simpa
  obtain ⟨hyx, hm, hall⟩ := @ordered_successor αᵒᵈ _ rest.reverse before.reverse x y hr hh
  have he : rest.reverse ++ x :: before.reverse = (before ++ x :: rest).reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [he, List.mem_reverse] at hm
  refine ⟨hyx, hm, fun z hz hzx => ?_⟩
  apply hall z _ hzx
  rw [he, List.mem_reverse]
  exact hz

theorem ordered_maximum (xs : List α) (hs : xs.Pairwise (· ≤ ·)) :
    xs.getLast? = xs.max? := by
  cases h : xs.getLast? with
  | none => have he := List.getLast?_eq_none_iff.mp h; simp [he]
  | some x =>
    obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.mp h
    symm
    letI : Std.Antisymm ((· ≤ ·) : α → α → Prop) := ⟨fun _ _ => le_antisymm⟩
    apply (List.max?_eq_some_iff (fun _ => le_rfl)
      (fun a b => (le_total a b).elim (fun h => Or.inr (max_eq_right h)) (fun h => Or.inl (max_eq_left h)))
      (fun a b c => by
        rcases le_total b c with h | h
        · rw [max_eq_right h]
          exact ⟨fun ha => ⟨h.trans ha, ha⟩, And.right⟩
        · rw [max_eq_left h]
          exact ⟨fun ha => ⟨ha, h.trans ha⟩, And.left⟩)).mpr
    refine ⟨by simp, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact (List.pairwise_append.mp hs).2.2 a ha x (by simp)
    · rw [List.mem_singleton] at ha
      exact ha.le

/-- Doubly linked local algorithms consume the node's stored neighbors. -/
def bypass (next : α → Option α) (prev : α → Option α)
    (left right : Option α) : (α → Option α) × (α → Option α) × ℕ :=
  (left.elim next (fun a => ListSplice.linkWrite next a right),
   right.elim prev (fun a => ListSplice.linkWrite prev a left),
   left.isSome.toNat + right.isSome.toNat)

theorem bypass_spec (next prev : α → Option α) (left right : Option α) :
    (∀ a, left = some a → (bypass next prev left right).1 a = right) ∧
    (∀ b, right = some b → (bypass next prev left right).2.1 b = left) ∧
    (bypass next prev left right).2.2 ≤ 2 := by
  cases left <;> cases right <;> simp [bypass, ListSplice.linkWrite]

/-- Work order of the four linked-list implementations of Problem 10-1. -/
inductive Operation where
  | search | insert | delete | successor | predecessor | minimum | maximum
  deriving DecidableEq

/-- Each case either follows a chain or uses a bounded number of local links. -/
def followsChain (sorted doubly : Bool) : Operation → Bool
  | .search => true
  | .insert => sorted
  | .delete => !doubly
  | .successor => !sorted
  | .predecessor => !sorted || !doubly
  | .minimum => !sorted
  | .maximum => !sorted || !doubly

def worstBudget (sorted doubly : Bool) (op : Operation) (n : ℕ) :=
  if followsChain sorted doubly op then n + 1 else 1

theorem linear_budget (sorted doubly : Bool) (op : Operation) (n : ℕ)
    (h : followsChain sorted doubly op = true) :
    n ≤ worstBudget sorted doubly op n ∧ worstBudget sorted doubly op n ≤ 2 * (n + 1) := by
  simp [worstBudget, h, Nat.mul_succ]
  omega

theorem constant_budget (sorted doubly : Bool) (op : Operation) (n : ℕ)
    (h : followsChain sorted doubly op = false) : worstBudget sorted doubly op n = 1 := by
  simp [worstBudget, h]

end CLRS.Elementary.ListCosts
