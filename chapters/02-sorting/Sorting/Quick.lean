import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Order.Basic

/-! Chapter 2, §2.3 and Exercises 2.2–2.4 and 2.7. -/

namespace FunctionalDataStructures.Sorting

open scoped List

variable {α κ : Type*} [LinearOrder κ]

private def quickLower (key : α → κ) (pivot : α) (xs : List α) : List α :=
  xs.filter fun x => decide (key x < key pivot)

private def quickUpper (key : α → κ) (pivot : α) (xs : List α) : List α :=
  xs.filter fun x => decide (key pivot ≤ key x)

private theorem quickLower_length (key : α → κ) (pivot : α) (xs : List α) :
    (quickLower key pivot xs).length ≤ xs.length := List.length_filter_le _ _

private theorem quickUpper_length (key : α → κ) (pivot : α) (xs : List α) :
    (quickUpper key pivot xs).length ≤ xs.length := List.length_filter_le _ _

private theorem quickPartition_perm (key : α → κ) (pivot : α) (xs : List α) :
    quickLower key pivot xs ++ quickUpper key pivot xs ~ xs := by
  simpa [quickLower, quickUpper, ← not_lt] using
    List.filter_append_perm (fun x => decide (key x < key pivot)) xs

/-- Two-way quicksort, with the first element as the pivot and ties on the right. -/
def quicksortKey (key : α → κ) : List α → List α
  | [] => []
  | pivot :: xs =>
    quicksortKey key (quickLower key pivot xs) ++
      pivot :: quicksortKey key (quickUpper key pivot xs)
termination_by xs => xs.length
decreasing_by
  · have := quickLower_length key pivot xs
    simpa using Nat.lt_succ_of_le this
  · have := quickUpper_length key pivot xs
    simpa using Nat.lt_succ_of_le this

/-- The order on elements is the order on their keys for the identity function. -/
def quicksort {α : Type*} [LinearOrder α] : List α → List α := quicksortKey id

theorem quicksortKey_perm (key : α → κ) : ∀ xs, quicksortKey key xs ~ xs
  | [] => by simp [quicksortKey]
  | pivot :: xs => by
    let lo := quickLower key pivot xs
    let hi := quickUpper key pivot xs
    have movingPivot : lo ++ pivot :: hi ~ pivot :: (lo ++ hi) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_append_singleton pivot lo).append_right hi
    rw [quicksortKey.eq_2]
    exact ((quicksortKey_perm key lo).append ((quicksortKey_perm key hi).cons pivot)).trans
      (movingPivot.trans ((quickPartition_perm key pivot xs).cons pivot))
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickUpper_length key pivot xs)

theorem quicksortKey_multiset (key : α → κ) (xs : List α) :
    (quicksortKey key xs : Multiset α) = xs := Quot.sound (quicksortKey_perm key xs)

theorem quicksortKey_sorted (key : α → κ) :
    ∀ xs, (quicksortKey key xs).Pairwise (fun a b => key a ≤ key b)
  | [] => by simp [quicksortKey]
  | pivot :: xs => by
    rw [quicksortKey.eq_2, List.pairwise_append, List.pairwise_cons]
    have lowerBound : ∀ a ∈ quicksortKey key (quickLower key pivot xs), key a ≤ key pivot := by
      intro a ha
      have hm := (quicksortKey_perm key _).mem_iff.mp ha
      exact le_of_lt (by simpa [quickLower] using (List.mem_filter.mp hm).2)
    have upperBound : ∀ a ∈ quicksortKey key (quickUpper key pivot xs), key pivot ≤ key a := by
      intro a ha
      have hm := (quicksortKey_perm key _).mem_iff.mp ha
      exact (by simpa [quickUpper] using (List.mem_filter.mp hm).2)
    refine ⟨quicksortKey_sorted key _, ⟨upperBound, quicksortKey_sorted key _⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact lowerBound a ha
    · exact le_trans (lowerBound a ha) (upperBound b hb)
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickUpper_length key pivot xs)

theorem quicksort_perm {α : Type*} [LinearOrder α] (xs : List α) : quicksort xs ~ xs :=
  quicksortKey_perm id xs

theorem quicksort_multiset {α : Type*} [LinearOrder α] (xs : List α) :
    (quicksort xs : Multiset α) = xs := quicksortKey_multiset id xs

theorem quicksort_sorted {α : Type*} [LinearOrder α] (xs : List α) :
    (quicksort xs).Pairwise (· ≤ ·) := quicksortKey_sorted id xs

/-- Exercise 2.2. Prepend the sorted elements to an accumulator using cons only. -/
def quicksort2Key (key : α → κ) : List α → List α → List α
  | [], acc => acc
  | pivot :: xs, acc =>
    quicksort2Key key (quickLower key pivot xs)
      (pivot :: quicksort2Key key (quickUpper key pivot xs) acc)
termination_by xs _ => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickUpper_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)

def quicksort2 {α : Type*} [LinearOrder α] : List α → List α → List α := quicksort2Key id

theorem quicksort2Key_eq (key : α → κ) :
    ∀ xs acc, quicksort2Key key xs acc = quicksortKey key xs ++ acc
  | [], acc => by simp [quicksort2Key, quicksortKey]
  | pivot :: xs, acc => by
    rw [quicksort2Key.eq_2, quicksortKey.eq_2]
    rw [quicksort2Key_eq key (quickUpper key pivot xs) acc]
    rw [quicksort2Key_eq key (quickLower key pivot xs)]
    simp only [List.append_assoc, List.cons_append]
termination_by xs _ => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickUpper_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)

theorem quicksort2_eq {α : Type*} [LinearOrder α] (xs acc : List α) :
    quicksort2 xs acc = quicksort xs ++ acc := quicksort2Key_eq id xs acc

private def quickEqual (key : α → κ) (pivot : α) (xs : List α) : List α :=
  xs.filter fun x => decide (key x = key pivot)

private def quickGreater (key : α → κ) (pivot : α) (xs : List α) : List α :=
  xs.filter fun x => decide (key pivot < key x)

private theorem quickGreater_length (key : α → κ) (pivot : α) (xs : List α) :
    (quickGreater key pivot xs).length ≤ xs.length := List.length_filter_le _ _

/-- Exercise 2.3. Three buckets, using strict comparisons for the recursive buckets. -/
def partition3Key (key : α → κ) (pivot : α) (xs : List α) :
    List α × List α × List α :=
  (quickLower key pivot xs, quickEqual key pivot xs, quickGreater key pivot xs)

def partition3 {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    List α × List α × List α := partition3Key id pivot xs

private theorem quickEqualGreater_perm (key : α → κ) (pivot : α) (xs : List α) :
    quickEqual key pivot xs ++ quickGreater key pivot xs ~ quickUpper key pivot xs := by
  let eqPivot := fun x => decide (key x = key pivot)
  have he : (quickUpper key pivot xs).filter eqPivot = quickEqual key pivot xs := by
    unfold quickUpper quickEqual
    rw [List.filter_filter]
    congr 1
    funext a
    by_cases h : key a = key pivot <;> simp [eqPivot, h]
  have hg : (quickUpper key pivot xs).filter (fun a => !eqPivot a) =
      quickGreater key pivot xs := by
    unfold quickUpper quickGreater
    rw [List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp [eqPivot, lt_iff_le_and_ne, ne_comm, and_comm]
  rw [← he, ← hg]
  exact List.filter_append_perm eqPivot _

/-- Quicksort with a bucket for pivot ties, so a group of equal keys is emitted at once. -/
def quicksort3Key (key : α → κ) : List α → List α
  | [] => []
  | pivot :: xs =>
    quicksort3Key key (quickLower key pivot xs) ++
      pivot :: (quickEqual key pivot xs ++ quicksort3Key key (quickGreater key pivot xs))
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickGreater_length key pivot xs)

def quicksort3 {α : Type*} [LinearOrder α] : List α → List α := quicksort3Key id

theorem quicksort3Key_perm (key : α → κ) : ∀ xs, quicksort3Key key xs ~ xs
  | [] => by simp [quicksort3Key]
  | pivot :: xs => by
    let lo := quickLower key pivot xs
    let eq := quickEqual key pivot xs
    let hi := quickGreater key pivot xs
    have movingPivot : lo ++ pivot :: (eq ++ hi) ~ pivot :: (lo ++ (eq ++ hi)) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_append_singleton pivot lo).append_right (eq ++ hi)
    have sortedBuckets :=
      (quicksort3Key_perm key lo).append
        (((quicksort3Key_perm key hi).append_left eq).cons pivot)
    have combined := (quickEqualGreater_perm key pivot xs).append_left lo
    rw [quicksort3Key.eq_2]
    exact sortedBuckets.trans (movingPivot.trans
      ((combined.trans (quickPartition_perm key pivot xs)).cons pivot))
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickGreater_length key pivot xs)

theorem quicksort3Key_sorted (key : α → κ) :
    ∀ xs, (quicksort3Key key xs).Pairwise (fun a b => key a ≤ key b)
  | [] => by simp [quicksort3Key]
  | pivot :: xs => by
    let es := quickEqual key pivot xs
    let gs := quickGreater key pivot xs
    have lowerBound : ∀ a ∈ quicksort3Key key (quickLower key pivot xs), key a ≤ key pivot := by
      intro a ha
      have hm := (quicksort3Key_perm key _).mem_iff.mp ha
      exact le_of_lt (by simpa [quickLower] using (List.mem_filter.mp hm).2)
    have sameKey : ∀ a ∈ es, key a = key pivot := by
      intro a ha
      exact (by simpa [es, quickEqual] using (List.mem_filter.mp ha).2)
    have upperBound : ∀ a ∈ quicksort3Key key gs, key pivot ≤ key a := by
      intro a ha
      have hm := (quicksort3Key_perm key _).mem_iff.mp ha
      exact le_of_lt (by simpa [gs, quickGreater] using (List.mem_filter.mp hm).2)
    have gePivot : ∀ a ∈ es ++ quicksort3Key key gs, key pivot ≤ key a := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ge_of_eq (sameKey a ha)
      · exact upperBound a ha
    rw [quicksort3Key.eq_2, List.pairwise_append, List.pairwise_cons, List.pairwise_append]
    refine ⟨quicksort3Key_sorted key _, ⟨gePivot, ?_, quicksort3Key_sorted key gs, ?_⟩, ?_⟩
    · apply List.pairwise_iff_get.mpr
      intro i j _
      rw [sameKey _ (List.get_mem ..), sameKey _ (List.get_mem ..)]
    · intro a ha b hb
      exact le_trans (le_of_eq (sameKey a ha)) (upperBound b hb)
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact lowerBound a ha
      · exact le_trans (lowerBound a ha) (gePivot b hb)
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickGreater_length key pivot xs)

theorem quicksort3_perm {α : Type*} [LinearOrder α] (xs : List α) : quicksort3 xs ~ xs :=
  quicksort3Key_perm id xs

theorem quicksort3_multiset {α : Type*} [LinearOrder α] (xs : List α) :
    (quicksort3 xs : Multiset α) = xs := Quot.sound (quicksort3_perm xs)

theorem quicksort3_sorted {α : Type*} [LinearOrder α] (xs : List α) :
    (quicksort3 xs).Pairwise (· ≤ ·) := quicksort3Key_sorted id xs

/-- Appendix B.1 charges the predicate on each element and one unit per filter entry. -/
def Tfilter (predicateCost : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => predicateCost x + Tfilter predicateCost xs + 1

theorem Tfilter_unit (xs : List α) : Tfilter (fun _ => 1) xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Tfilter, ih, List.length_cons]
    omega

/-- Exercise 2.4 uses this cost recurrence, including both filter traversals. -/
def Tquicksort {α : Type*} [LinearOrder α] : List α → Nat
  | [] => 1
  | pivot :: xs =>
    Tquicksort (quickLower id pivot xs) + Tquicksort (quickUpper id pivot xs) +
      2 * Tfilter (fun _ => 1) xs + 1
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length id pivot xs)
  · exact Nat.lt_succ_of_le (quickUpper_length id pivot xs)

def quickWorstCost (n : Nat) : Nat := 2 * (n * n) + 2 * n + 1

theorem Tquicksort_sorted {α : Type*} [LinearOrder α] (xs : List α)
    (hs : xs.Pairwise (· ≤ ·)) : Tquicksort xs = quickWorstCost xs.length := by
  induction xs with
  | nil => simp [Tquicksort, quickWorstCost]
  | cons a xs ih =>
    have h := List.pairwise_cons.mp hs
    have hlo : quickLower id a xs = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simpa using not_lt_of_ge (h.1 x hx))
    have hhi : quickUpper id a xs = xs :=
      List.filter_eq_self.mpr (fun x hx => by simpa using h.1 x hx)
    simp only [Tquicksort.eq_2, hlo, hhi, Tquicksort.eq_1, ih h.2, Tfilter_unit,
      quickWorstCost, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

private theorem quickWorstCost_split (m n : Nat) :
    quickWorstCost m + quickWorstCost n + 2 * (2 * (m + n) + 1) + 1 ≤
      quickWorstCost (m + n + 1) := by
  simp only [quickWorstCost, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have h₁ := Nat.zero_le (m * n)
  have h₂ := Nat.zero_le (n * m)
  omega

theorem Tquicksort_worst {α : Type*} [LinearOrder α] :
    ∀ xs : List α, Tquicksort xs ≤ quickWorstCost xs.length
  | [] => by simp [Tquicksort, quickWorstCost]
  | pivot :: xs => by
    let lo := quickLower id pivot xs
    let hi := quickUpper id pivot xs
    have lengthSplit : lo.length + hi.length = xs.length := by
      simpa only [List.length_append] using (quickPartition_perm id pivot xs).length_eq
    have h₁ := Tquicksort_worst lo
    have h₂ := Tquicksort_worst hi
    have bound := quickWorstCost_split lo.length hi.length
    rw [lengthSplit] at bound
    rw [Tquicksort.eq_2, Tfilter_unit, List.length_cons]
    change Tquicksort lo + Tquicksort hi + 2 * (2 * xs.length + 1) + 1 ≤ _
    omega
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length id pivot xs)
  · exact Nat.lt_succ_of_le (quickUpper_length id pivot xs)

/-! ## Exercise 2.7 · Stability of keyed quicksort -/

private theorem filter_key_bucket (key : α → κ) (k : κ) (p : α → Bool)
    (keep : Bool) (h : ∀ a, key a = k → p a = keep) (xs : List α) :
    (xs.filter p).filter (fun a => decide (key a = k)) =
      if keep then xs.filter (fun a => decide (key a = k)) else [] := by
  rw [List.filter_filter]
  cases keep
  · simp only [Bool.false_eq_true, if_false]
    apply List.filter_eq_nil_iff.mpr
    intro a _
    by_cases ha : key a = k
    · simp [ha, h a ha]
    · simp [ha]
  · simp only [if_true]
    congr 1
    funext a
    by_cases ha : key a = k
    · simp [ha, h a ha]
    · simp [ha]

/-- Every equal-key subsequence is preserved by two-way keyed quicksort. -/
theorem quicksortKey_stable (key : α → κ) (k : κ) :
    ∀ xs, (quicksortKey key xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k))
  | [] => by simp [quicksortKey]
  | pivot :: xs => by
    have hlo := filter_key_bucket key k (fun a => decide (key a < key pivot))
      (decide (k < key pivot)) (fun a ha => by simp only [ha]) xs
    have hhi := filter_key_bucket key k (fun a => decide (key pivot ≤ key a))
      (decide (key pivot ≤ k)) (fun a ha => by simp only [ha]) xs
    rw [quicksortKey.eq_2, List.filter_append, List.filter_cons,
      quicksortKey_stable key k (quickLower key pivot xs),
      quicksortKey_stable key k (quickUpper key pivot xs)]
    change (xs.filter (fun a => decide (key a < key pivot))).filter _ ++ _ = _
    rw [hlo]
    simp only [quickUpper, hhi]
    by_cases hlt : k < key pivot
    · have hne : key pivot ≠ k := ne_of_gt hlt
      simp [hlt, not_le_of_gt hlt, hne]
    · simp [hlt, le_of_not_gt hlt, List.filter_cons]
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickUpper_length key pivot xs)

/-- Three-way keyed quicksort preserves equal-key subsequences as well. -/
theorem quicksort3Key_stable (key : α → κ) (k : κ) :
    ∀ xs, (quicksort3Key key xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k))
  | [] => by simp [quicksort3Key]
  | pivot :: xs => by
    have hlo := filter_key_bucket key k (fun a => decide (key a < key pivot))
      (decide (k < key pivot)) (fun a ha => by simp only [ha]) xs
    have heq := filter_key_bucket key k (fun a => decide (key a = key pivot))
      (decide (k = key pivot)) (fun a ha => by simp only [ha]) xs
    have hhi := filter_key_bucket key k (fun a => decide (key pivot < key a))
      (decide (key pivot < k)) (fun a ha => by simp only [ha]) xs
    rw [quicksort3Key.eq_2, List.filter_append, List.filter_cons, List.filter_append,
      quicksort3Key_stable key k (quickLower key pivot xs),
      quicksort3Key_stable key k (quickGreater key pivot xs)]
    simp only [quickLower, quickEqual, quickGreater, hlo, heq, hhi]
    rcases lt_trichotomy k (key pivot) with hlt | he | hgt
    · simp [hlt, ne_of_lt hlt, ne_of_gt hlt, not_lt_of_ge (le_of_lt hlt)]
    · simp [he, List.filter_cons]
    · simp [hgt, ne_of_lt hgt, ne_of_gt hgt, not_lt_of_ge (le_of_lt hgt), List.filter_cons]
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (quickLower_length key pivot xs)
  · exact Nat.lt_succ_of_le (quickGreater_length key pivot xs)

end FunctionalDataStructures.Sorting
