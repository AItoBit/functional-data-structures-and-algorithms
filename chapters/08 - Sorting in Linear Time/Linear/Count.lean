import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Vector.Basic

/-! # Stable counting by key-indexed reservoirs

A vector has one reservoir per key. Visiting records from right to left
conses each record onto the front of its reservoir. Concatenating the
reservoirs places them in the blocks determined by cumulative counts.
-/
namespace CLRS.Linear.Count
variable {α : Type*} {k : ℕ}

def gather (key : α → Fin k) : List α → Vector (List α) k
  | [] => Vector.replicate k []
  | x :: xs =>
    let b := gather key xs
    let i := key x
    b.set i (x :: b[i.val]) i.isLt

theorem gather_eq (key : α → Fin k) (xs : List α) (i : Fin k) :
    (gather key xs)[i.val] = xs.filter (fun x => decide (key x = i)) := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    by_cases h : key x = i
    · simp [gather, h, ih]
    · have h' : (key x).val ≠ i.val := fun e => h (Fin.ext e)
      simp [gather, h, ih, Vector.getElem_set_ne _ _ h']

def sort (key : α → Fin k) (xs : List α) : List α :=
  let b := gather key xs
  (List.finRange k).flatMap fun i => b[i.val]

private theorem filter_buckets (key : α → Fin k) (xs : List α) (j : Fin k)
    (is : List (Fin k)) (h : is.Nodup) :
    ((is.flatMap fun i => xs.filter (fun x => decide (key x = i))).filter
      (fun x => decide (key x = j))) =
      if j ∈ is then xs.filter (fun x => decide (key x = j)) else [] := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons, List.filter_append, ih hs]
    by_cases e : i = j
    · subst i
      simp [hn, List.filter_filter]
    · have empty : ((xs.filter (fun x => decide (key x = i))).filter
          (fun x => decide (key x = j))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx he
        have h₁ := of_decide_eq_true (List.mem_filter.mp hx).2
        have h₂ := of_decide_eq_true he
        exact e (h₁.symm.trans h₂)
      simp [empty, Ne.symm e]

/-- Every tied subsequence is preserved verbatim. -/
theorem filter_sort (key : α → Fin k) (xs : List α) (j : Fin k) :
    (sort key xs).filter (fun x => decide (key x = j)) =
      xs.filter (fun x => decide (key x = j)) := by
  unfold sort
  simp only [gather_eq]
  rw [filter_buckets key xs j _ (List.nodup_finRange k), if_pos (List.mem_finRange j)]

theorem sort_sorted (key : α → Fin k) (xs : List α) :
    (sort key xs).Pairwise (fun a b => key a ≤ key b) := by
  unfold sort
  simp only [gather_eq]
  have eq (i : Fin k) (x : α) (h : x ∈ xs.filter (fun y => decide (key y = i))) :
      key x = i := of_decide_eq_true (List.mem_filter.mp h).2
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_iff_getElem.mpr
    intro j l hj hl _
    rw [eq i _ (List.getElem_mem hj), eq i _ (List.getElem_mem hl)]
  · exact (List.pairwise_le_finRange k).imp (fun hij x hx y hy => by rw [eq _ _ hx, eq _ _ hy]; exact hij)

private theorem count_key_filter [DecidableEq α] (key : α → Fin k) (a : α) (xs : List α) :
    (xs.filter (fun x => decide (key x = key a))).count a = xs.count a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp [ih]
    · by_cases e : key x = key a <;> simp [h, e, ih, Ne.symm h]

theorem sort_perm (key : α → Fin k) (xs : List α) : (sort key xs).Perm xs := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  rw [← count_key_filter key a (sort key xs), filter_sort, count_key_filter]

/-- Unit passes charge vector initialization, key dispatch, bucket visits
and output writes. Operations use indexed storage and linked reservoirs. -/
def work (k n : ℕ) : ℕ := k+n+k+n

theorem work_exact (k n : ℕ) : work k n = 2*(k+n) := by unfold work; omega

theorem work_linear {k n C : ℕ} (h : k ≤ C*n) :
    n ≤ work k n ∧ work k n ≤ (2*(C+1))*n := by
  constructor
  · unfold work; omega
  · rw [work_exact, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)

end CLRS.Linear.Count
