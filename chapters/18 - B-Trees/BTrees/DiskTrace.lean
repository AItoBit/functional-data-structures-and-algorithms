import Mathlib.Data.List.Basic

namespace CLRS.BTrees.DiskTrace

/-- Per-level charges for inserting with the root already resident. Each
child is read once before inspecting or splitting it. A split writes the
parent and two halves. The leaf insertion writes one page. -/
def writes (splits : List Bool) : ℕ :=
  splits.foldr (fun b n => if b then n+3 else n) 1

theorem writes_bound (splits : List Bool) : writes splits ≤ 3*splits.length+1 := by
  induction splits with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [writes] at * <;> omega

/-- A root split may occur before descending. It allocates a new root
and a right half. Allocation does not require reading either page. -/
def insertionIO (rootSplit : Bool) (childSplits : List Bool) : ℕ × ℕ :=
  (childSplits.length, writes (rootSplit :: childSplits))

theorem insertionIO_bound (rootSplit : Bool) (childSplits : List Bool) :
    (insertionIO rootSplit childSplits).1 + (insertionIO rootSplit childSplits).2 ≤
      4*childSplits.length+4 := by
  have b := writes_bound (rootSplit :: childSplits)
  simp [insertionIO]
  simp only [List.length_cons] at b
  omega

/-- The path excludes the resident root. Entries can also name freshly
allocated pages; these are excluded from disk reads. -/
def diskReads [DecidableEq α] (resident allocated path : List α) : List α :=
  path.filter fun x => decide (x ∉ resident ∧ x ∉ allocated)

theorem diskReads_no_redundant [DecidableEq α] (resident allocated path : List α)
    (h : path.Nodup) :
    (diskReads resident allocated path).Nodup ∧
    ∀ x ∈ diskReads resident allocated path, x ∉ resident ∧ x ∉ allocated := by
  refine ⟨h.filter _, ?_⟩
  intro x hx
  simpa [diskReads] using (List.mem_filter.mp hx).2

/-- The unconditional read in the pseudocode is redundant precisely when
its selected child is already resident at that call. -/
def redundantRead [DecidableEq α] (resident : List α) (child : α) : Bool :=
  decide (child ∈ resident)

theorem redundantRead_iff [DecidableEq α] (resident : List α) (child : α) :
    redundantRead resident child = true ↔ child ∈ resident := by simp [redundantRead]

/-- Every write to an existing page during a split or a leaf insert changes
the number of stored keys and therefore changes the serialized page. -/
theorem modified_page_counts (t p leaf : ℕ) (degree : 2 ≤ t) :
    2*t-1 ≠ t-1 ∧ p ≠ p+1 ∧ leaf ≠ leaf+1 := by omega

end CLRS.BTrees.DiskTrace
