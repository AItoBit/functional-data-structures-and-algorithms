import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup

/-! # Mergeable min-heaps represented by linked lists

The content models use unique keys. Work counts key comparisons for union and
node visits for a scan. The disjoint destructive splice is verified separately.
-/
namespace CLRS.Elementary.ListHeap

variable {α : Type*} [LinearOrder α]

def make : List α := []

/-- Insert a fresh key into a sorted list, counting the comparisons. -/
def insertSorted (x : α) : List α → List α × ℕ
  | [] => ([x], 0)
  | y :: ys =>
    if x ≤ y then (x :: y :: ys, 1)
    else let (zs, work) := insertSorted x ys; (y :: zs, work + 1)

theorem insertSorted_values (x : α) (xs : List α) :
    (insertSorted x xs).1 = xs.orderedInsert (· ≤ ·) x := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih => by_cases h : x ≤ y <;> simp [insertSorted, List.orderedInsert, h, ih]

theorem insertSorted_correct (x : α) (xs : List α) (hs : xs.Pairwise (· ≤ ·))
    (hn : xs.Nodup) (hx : x ∉ xs) :
    (insertSorted x xs).1.Pairwise (· ≤ ·) ∧ (insertSorted x xs).1.Nodup ∧
      ∀ a, a ∈ (insertSorted x xs).1 ↔ a = x ∨ a ∈ xs := by
  rw [insertSorted_values]
  refine ⟨List.Sorted.orderedInsert x xs hs, (List.perm_orderedInsert _ x xs).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨hx, hn⟩), fun a => ?_⟩
  exact List.mem_orderedInsert _

theorem insertSorted_bound (x : α) (xs : List α) : (insertSorted x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih => by_cases h : x ≤ y <;> simp [insertSorted, h, ih]

theorem insertSorted_worst (x : α) (xs : List α) (h : ∀ a ∈ xs, a < x) :
    (insertSorted x xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [insertSorted, not_le.mpr (h y (by simp)), ih (fun a ha => h a (by simp [ha]))]

/-- Unsorted insertion assumes the caller supplies a fresh key. -/
def insertUnsorted (x : α) (xs : List α) := x :: xs

omit [LinearOrder α] in
theorem insertUnsorted_correct (x : α) (xs : List α) (hx : x ∉ xs) (hs : xs.Nodup) :
    (insertUnsorted x xs).Nodup ∧ ∀ a, a ∈ insertUnsorted x xs ↔ a = x ∨ a ∈ xs := by
  simp [insertUnsorted, List.nodup_cons, hx, hs]

def minimumSorted (xs : List α) := xs.head?

def extractSorted : List α → Option (α × List α)
  | [] => none
  | x :: xs => some (x, xs)

theorem minimumSorted_correct (xs : List α) (hs : xs.Pairwise (· ≤ ·)) :
    minimumSorted xs = xs.min? := by
  exact (List.min?_eq_head? (hs.imp fun h => min_eq_left h)).symm

theorem extractSorted_correct {xs : List α} {x : α} {rest : List α}
    (hs : xs.Pairwise (· ≤ ·)) (h : extractSorted xs = some (x, rest)) :
    xs = x :: rest ∧ xs.min? = some x ∧ rest.Pairwise (· ≤ ·) := by
  cases xs with
  | nil => simp [extractSorted] at h
  | cons a as =>
    simp [extractSorted] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, (minimumSorted_correct _ hs).symm, (List.pairwise_cons.mp hs).2⟩

def minimumUnsorted (xs : List α) := (xs.min?, xs.length - 1)

/-- Two scans. The first finds the minimum and the second unlinks its node. -/
def extractUnsorted (xs : List α) : Option (α × List α) :=
  xs.min?.map (fun x => (x, xs.erase x))

theorem extractUnsorted_correct {xs : List α} {x : α} {rest : List α}
    (hn : xs.Nodup) (h : extractUnsorted xs = some (x, rest)) :
    xs.min? = some x ∧ (x :: rest).Perm xs ∧ x ∉ rest ∧ rest.Nodup := by
  simp only [extractUnsorted, Option.map_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  cases h
  have hp := List.perm_cons_erase (List.min?_mem (fun a b => (le_total a b).elim (fun h => Or.inl (min_eq_left h)) (fun h => Or.inr (min_eq_right h))) hm)
  exact ⟨hm, hp.symm, (List.nodup_cons.mp (hp.nodup_iff.mp hn)).1,
    (List.nodup_cons.mp (hp.nodup_iff.mp hn)).2⟩

def extractUnsortedBudget (xs : List α) := xs.length - 1 + xs.length

omit [LinearOrder α] in
theorem unsorted_extraction_budget (xs : List α) :
    xs.length ≤ extractUnsortedBudget xs ∧ extractUnsortedBudget xs ≤ 2 * xs.length := by
  unfold extractUnsortedBudget
  omega

/-- Two-finger merge with one comparison when taking a smaller head, and at
most two including the equality case. -/
def merge : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if x < y then
      let (zs, work) := merge xs (y :: ys)
      (x :: zs, work + 1)
    else if y < x then
      let (zs, work) := merge (x :: xs) ys
      (y :: zs, work + 2)
    else
      let (zs, work) := merge xs ys
      (x :: zs, work + 2)
termination_by xs ys => xs.length + ys.length

@[simp] theorem merge_nil_left (ys : List α) : merge [] ys = (ys, 0) := by rw [merge]
@[simp] theorem merge_nil_right (xs : List α) : merge xs [] = (xs, 0) := by
  cases xs <;> rw [merge]

theorem merge_mem (xs ys : List α) (z : α) :
    z ∈ (merge xs ys).1 ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs, ys using merge.induct with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys h zs w eq ih =>
    simp only [merge, h, ↓reduceIte, List.mem_cons, ih]
    aesop
  | case4 x xs y ys h h' zs w eq ih =>
    simp only [merge, h, h', ↓reduceIte, List.mem_cons, ih]
    aesop
  | case5 x xs y ys h h' zs w eq ih =>
    have he : x = y := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    subst y
    simp only [merge, lt_irrefl, ↓reduceIte, List.mem_cons, ih]
    aesop

theorem merge_sorted (xs ys : List α) (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) : (merge xs ys).1.Pairwise (· < ·) := by
  induction xs, ys using merge.induct with
  | case1 => simpa only [merge_nil_left] using hy
  | case2 => simpa only [merge_nil_right] using hx
  | case3 x xs y ys h zs w eq ih =>
    rw [merge, if_pos h, List.pairwise_cons]
    refine ⟨fun z hz => ?_, ih hx.tail hy⟩
    rcases (merge_mem _ _ _).mp hz with hz | hz
    · exact (List.pairwise_cons.mp hx).1 z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact h.trans ((List.pairwise_cons.mp hy).1 z hz)
  | case4 x xs y ys h h' zs w eq ih =>
    rw [merge, if_neg h, if_pos h', List.pairwise_cons]
    refine ⟨fun z hz => ?_, ih hx hy.tail⟩
    rcases (merge_mem _ _ _).mp hz with hz | hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact h'
      · exact h'.trans ((List.pairwise_cons.mp hx).1 z hz)
    · exact (List.pairwise_cons.mp hy).1 z hz
  | case5 x xs y ys h h' zs w eq ih =>
    have he : x = y := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    subst y
    rw [merge, if_neg h, if_neg h', List.pairwise_cons]
    exact ⟨fun z hz => (merge_mem _ _ _).mp hz |>.elim
      ((List.pairwise_cons.mp hx).1 z) ((List.pairwise_cons.mp hy).1 z), ih hx.tail hy.tail⟩

theorem merge_work (xs ys : List α) : (merge xs ys).2 ≤ 2 * (xs.length + ys.length) := by
  induction xs, ys using merge.induct with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys h zs w eq ih => simp only [merge, h, ↓reduceIte, List.length_cons] at *; omega
  | case4 x xs y ys h h' zs w eq ih =>
    simp only [merge, h, h', ↓reduceIte, List.length_cons] at *; omega
  | case5 x xs y ys h h' zs w eq ih =>
    simp only [merge, h, h', ↓reduceIte, List.length_cons] at *; omega

/-- Inputs whose keys are separated traverse every node of the smaller-key list. -/
theorem merge_all_left (xs : List α) (y : α) (ys : List α)
    (h : ∀ x ∈ xs, x < y) : (merge xs (y :: ys)).2 = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [merge, if_pos (h x (by simp))]
    change (merge xs (y :: ys)).2 + 1 = xs.length + 1
    rw [ih (fun a ha => h a (by simp [ha]))]

theorem merge_all_right (x : α) (xs ys : List α)
    (h : ∀ y ∈ ys, y < x) : (merge (x :: xs) ys).2 = 2 * ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    rw [merge, if_neg (not_lt_of_gt hy), if_pos hy]
    change (merge (x :: xs) ys).2 + 2 = 2 * (ys.length + 1)
    rw [ih (fun a ha => h a (by simp [ha])), Nat.mul_succ]

theorem merge_length (xs ys : List α) : (merge xs ys).1.length ≤ xs.length + ys.length := by
  induction xs, ys using merge.induct with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys h zs w eq ih =>
    simp only [merge, h, ↓reduceIte, List.length_cons] at *
    omega
  | case4 x xs y ys h h' zs w eq ih =>
    simp only [merge, h, h', ↓reduceIte, List.length_cons] at *
    omega
  | case5 x xs y ys h h' zs w eq ih =>
    simp only [merge, h, h', ↓reduceIte, List.length_cons] at *
    omega

end CLRS.Elementary.ListHeap
