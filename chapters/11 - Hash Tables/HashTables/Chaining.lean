import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole

namespace CLRS.HashTables.Chaining

/-- Each slot stores the keys in its chain, newest first. -/
abbrev Table (ι α : Type*) := ι → List α

def empty : Table ι α := fun _ => []

def insert [DecidableEq ι] (h : α → ι) (T : Table ι α) (x : α) : Table ι α :=
  Function.update T (h x) (x :: T (h x))

def Valid (h : α → ι) (T : Table ι α) : Prop :=
  ∀ i x, x ∈ T i → h x = i

theorem empty_valid (h : α → ι) : Valid h empty := by
  intro i x hx
  simp [empty] at hx

theorem insert_valid [DecidableEq ι] (h : α → ι) {T : Table ι α} (valid : Valid h T) (x : α) :
    Valid h (insert h T x) := by
  intro i y hy
  by_cases e : i = h x
  · subst i
    simp only [insert, Function.update_self, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · exact valid _ _ hy
  · simp only [insert, Function.update_of_ne e] at hy
    exact valid _ _ hy

def scan [DecidableEq α] (x : α) : List α → Bool × ℕ
  | [] => (false, 0)
  | y :: ys =>
    if x = y then (true, 1)
    else let (ok, work) := scan x ys; (ok, work + 1)

def search [DecidableEq α] (h : α → ι) (T : Table ι α) (x : α) : Bool × ℕ :=
  scan x (T (h x))

theorem scan_spec [DecidableEq α] (x : α) (xs : List α) :
    (scan x xs).1 = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [scan]
  | cons y ys ih => by_cases e : x = y <;> simp [scan, e, ih]

theorem search_spec [DecidableEq α] (h : α → ι) {T : Table ι α} (valid : Valid h T) (x : α) :
    (search h T x).1 = true ↔ ∃ i, x ∈ T i := by
  rw [search, scan_spec]
  exact ⟨fun hx => ⟨h x, hx⟩, fun ⟨i, hi⟩ => (valid i x hi) ▸ hi⟩

theorem scan_bound [DecidableEq α] (x : α) (xs : List α) :
    (scan x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons y ys ih => by_cases e : x = y <;> simp [scan, e, ih]

theorem scan_miss [DecidableEq α] (x : α) (xs : List α) (h : x ∉ xs) :
    scan x xs = (false, xs.length) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp [scan, h.1, ih h.2]

theorem scan_hit [DecidableEq α] (x : α) (pre post : List α) (h : x ∉ pre) :
    scan x (pre ++ x :: post) = (true, pre.length + 1) := by
  induction pre with
  | nil => simp [scan]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp [scan, h.1, ih h.2, Nat.add_assoc]

/-- Build by inserting elements from left to right. -/
def build [DecidableEq ι] (h : α → ι) (xs : List α) : Table ι α :=
  xs.foldl (insert h) empty

theorem build_trace :
    let T := build (fun k : ℕ => k % 9) [5,28,19,15,20,33,12,17,10]
    (List.range 9).map T = [[],[10,19,28],[20],[12],[],[5],[33,15],[],[17]] := by decide

/-- A pointer deletion replaces the two surrounding links, with the head
register replacing the predecessor link when the predecessor is null. -/
structure Links (ι : Type*) where
  head : Option ι
  next : ι → Option ι
  prev : ι → Option ι

def unlink [DecidableEq ι] (L : Links ι) (x : ι) : Links ι :=
  let p := L.prev x
  let q := L.next x
  ⟨if p.isNone then q else L.head,
    p.elim L.next (fun i => Function.update L.next i q),
    q.elim L.prev (fun j => Function.update L.prev j p)⟩

theorem unlink_local [DecidableEq ι] (L : Links ι) (x : ι) :
    (L.prev x = none → (unlink L x).head = L.next x) ∧
    (∀ p, L.prev x = some p → (unlink L x).next p = L.next x) ∧
    (∀ q, L.next x = some q → (unlink L x).prev q = L.prev x) := by
  exact ⟨fun h => by simp [unlink, h],
    fun p h => by simp [unlink, h], fun q h => by simp [unlink, h]⟩

section Sorted
variable [LinearOrder α]

/-- An ordered scan stops as soon as the current key reaches the query. -/
def scanSorted (x : α) : List α → Bool × ℕ
  | [] => (false, 0)
  | y :: ys =>
    if x ≤ y then (decide (x = y), 1)
    else let (ok, visits) := scanSorted x ys; (ok, visits + 1)

theorem scanSorted_spec (x : α) (xs : List α) (s : xs.Pairwise (· ≤ ·)) :
    (scanSorted x xs).1 = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [scanSorted]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · by_cases eq : x = y
      · simp [scanSorted, h, eq]
      · have no : x ∉ ys := fun hx =>
          (ne_of_lt (lt_of_le_of_ne h eq)) (le_antisymm h ((List.pairwise_cons.mp s).1 x hx))
        simp [scanSorted, h, eq, no]
    · have eq : x ≠ y := fun e => h (le_of_eq e)
      simp [scanSorted, h, eq, ih s.tail]

theorem scanSorted_hit (x : α) (xs : List α) (s : xs.Pairwise (· ≤ ·)) (mem : x ∈ xs) :
    scanSorted x xs = scan x xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [scanSorted, scan, eq]
    · have hy : x ∈ ys := (List.mem_cons.mp mem).resolve_left eq
      have nle : ¬ x ≤ y := fun h => eq (le_antisymm h ((List.pairwise_cons.mp s).1 x hy))
      simp [scanSorted, scan, eq, nle, ih s.tail hy]

theorem scanSorted_miss_bound (x : α) (xs : List α) :
    (scanSorted x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scanSorted]
  | cons y ys ih => by_cases e : x ≤ y <;> simp [scanSorted, e, ih]

theorem scanSorted_worst_miss (x : α) (xs : List α) (h : ∀ y ∈ xs, y < x) :
    scanSorted x xs = (false, xs.length) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [scanSorted, not_le_of_gt (h y (by simp)), ih (fun z hz => h z (by simp [hz]))]

def insertSorted (x : α) : List α → List α × ℕ
  | [] => ([x], 0)
  | y :: ys =>
    if x ≤ y then (x :: y :: ys, 1)
    else let (zs, work) := insertSorted x ys; (y :: zs, work + 1)

theorem insertSorted_mem (x z : α) (xs : List α) :
    z ∈ (insertSorted x xs).1 ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    by_cases e : x ≤ y <;> simp [insertSorted, e, ih, or_left_comm]

theorem insertSorted_sorted (x : α) (xs : List α) (s : xs.Pairwise (· ≤ ·)) :
    (insertSorted x xs).1.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp only [insertSorted, if_pos h, List.pairwise_cons]
      refine ⟨?_, (List.pairwise_cons.mp s).1, s.tail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact h.trans ((List.pairwise_cons.mp s).1 z hz)
    · simp only [insertSorted, if_neg h, List.pairwise_cons]
      refine ⟨?_, ih s.tail⟩
      intro z hz
      rcases (insertSorted_mem x z ys).mp hz with rfl | hz
      · exact le_of_not_ge h
      · exact (List.pairwise_cons.mp s).1 z hz

theorem insertSorted_bound (x : α) (xs : List α) :
    (insertSorted x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih => by_cases e : x ≤ y <;> simp [insertSorted, e, ih]

theorem insertSorted_worst (x : α) (xs : List α) (h : ∀ y ∈ xs, y < x) :
    (insertSorted x xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [insertSorted, not_le_of_gt (h y (by simp)), ih (fun z hz => h z (by simp [hz]))]

end Sorted
end CLRS.HashTables.Chaining
