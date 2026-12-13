import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

/-! # Groups and middle elements -/
namespace CLRS.OrderStats.Det

variable {α : Type*}

def groups (k : ℕ) (xs : List α) : List (List α) :=
  if _h : 0 < k ∧ 0 < xs.length then xs.take k :: groups k (xs.drop k) else []
termination_by xs.length
decreasing_by simp; omega

theorem groups_flatten (k : ℕ) (hk : 0 < k) (xs : List α) :
    (groups k xs).flatten = xs := by
  rw [groups]
  split
  · next h =>
    simp only [List.flatten_cons]
    rw [groups_flatten k hk (xs.drop k), List.take_append_drop]
  · have h : xs.length = 0 := by omega
    simp [List.length_eq_zero_iff.mp h]
termination_by xs.length
decreasing_by simp; omega

theorem groups_nonempty (k : ℕ) (xs : List α) (g : List α) (hg : g ∈ groups k xs) :
    0 < g.length := by
  rw [groups] at hg
  split at hg
  · next h =>
    rcases List.mem_cons.mp hg with e | e
    · rw [e, List.length_take]; omega
    · exact groups_nonempty k (xs.drop k) g e
  · simp at hg
termination_by xs.length
decreasing_by simp; omega

theorem groups_length (k : ℕ) (hk : 0 < k) (xs : List α) :
    (groups k xs).length = (xs.length + k - 1) / k := by
  rw [groups]
  split
  · next h =>
    rw [List.length_cons,groups_length k hk,List.length_drop]
    by_cases q : k ≤ xs.length
    · have e : xs.length + k - 1 = (xs.length-k+k-1)+k := by omega
      rw [e, Nat.add_div_right _ hk]
    · have e : xs.length - k + k - 1 < k := by omega
      have e₁ : k ≤ xs.length + k - 1 := by omega
      have e₂ : xs.length + k - 1 < k * 2 := by omega
      rw [Nat.div_eq_of_lt e]
      have hu := (Nat.div_lt_iff_lt_mul hk).2 (by simpa [Nat.mul_comm] using e₂ : xs.length + k - 1 < 2*k)
      have hl := (Nat.le_div_iff_mul_le hk).2 (by simpa using e₁ : 1*k ≤ xs.length + k - 1)
      omega
  · have h : xs.length = 0 := by omega
    simp [h, Nat.div_eq_of_lt (by omega : k-1<k)]
termination_by xs.length
decreasing_by simp; omega

/-- All full groups precede a possible incomplete final group. -/
theorem groups_short (k : ℕ) (xs : List α) :
    ((groups k xs).filter (fun g => decide (g.length < k))).length ≤ 1 := by
  rw [groups]
  split
  · next h =>
    by_cases q : k ≤ xs.length
    · simp [List.length_take, min_eq_left q, groups_short k (xs.drop k)]
    · have e : xs.drop k = [] := by apply List.drop_eq_nil_of_le; omega
      have ee : groups k ([] : List α) = [] := by rw [groups]; simp
      simp [e,ee,List.length_take,show xs.length < k by omega]
  · simp
termination_by xs.length
decreasing_by simp; omega

variable [LinearOrder α]

def middle (xs : List α) : Option α := (xs.insertionSort (· ≤ ·))[(xs.length-1)/2]?

theorem middle_mem {xs : List α} {x : α} (h : middle xs = some x) : x ∈ xs := by
  have H := List.mem_of_getElem? h
  exact (List.perm_insertionSort (· ≤ ·) xs).mem_iff.mp H

theorem middle_exists (xs : List α) (h : 0 < xs.length) : ∃ x, middle xs = some x := by
  unfold middle
  have H : (xs.length-1)/2 < (xs.insertionSort (· ≤ ·)).length := by
    rw [(List.perm_insertionSort (· ≤ ·) xs).length_eq]
    omega
  rw [List.getElem?_eq_getElem H]
  exact ⟨_,rfl⟩

def medians (k : ℕ) (xs : List α) := (groups k xs).filterMap middle

theorem medians_length (k : ℕ) (xs : List α) : (medians k xs).length = (groups k xs).length := by
  unfold medians
  have H : ∀ g ∈ groups k xs, ∃ x, middle g = some x :=
    fun g hg => middle_exists g (groups_nonempty k xs g hg)
  generalize groups k xs = gs at H ⊢
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨x,h⟩ := H g (by simp)
    simp only [List.filterMap_cons,h,List.length_cons]
    rw [ih (fun g hg => H g (List.mem_cons_of_mem _ hg))]

theorem medians_mem {k : ℕ} (hk : 0 < k) {xs : List α} {x : α}
    (h : x ∈ medians k xs) : x ∈ xs := by
  obtain ⟨g,hg,hx⟩ := List.mem_filterMap.mp h
  rw [← groups_flatten k hk xs]
  exact List.mem_flatten.mpr ⟨g,hg,middle_mem hx⟩

end CLRS.OrderStats.Det
