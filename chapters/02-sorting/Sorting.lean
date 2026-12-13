import Sorting.Insertion
import Sorting.Quick
import Sorting.Merge
import Sorting.Natural
import Sorting.Exercises

/-! Chapter 2 · Sorting, by Tobias Nipkow and Christian Sternagel. -/

namespace FunctionalDataStructures.Sorting

variable {α : Type*} [LinearOrder α]

theorem quicksort_spec : IsSorting (@quicksort α _) :=
  fun xs => ⟨quicksort_sorted xs, quicksort_multiset xs⟩

theorem msort_spec : IsSorting (@msort α _) :=
  fun xs => ⟨msort_sorted xs, Multiset.coe_eq_coe.mpr (msort_perm xs)⟩

theorem msortBU_spec : IsSorting (@msortBU α _) :=
  fun xs => ⟨msortBU_sorted xs, Multiset.coe_eq_coe.mpr (msortBU_perm xs)⟩

theorem nmsort_spec : IsSorting (@nmsort α _) :=
  fun xs => ⟨nmsort_sorted xs, nmsort_multiset xs⟩

theorem quicksort2_spec : IsSorting (fun xs : List α => quicksort2 xs []) := by
  intro xs
  simpa only [quicksort2_eq, List.append_nil] using quicksort_spec xs

theorem quicksort3_spec : IsSorting (@quicksort3 α _) :=
  fun xs => ⟨quicksort3_sorted xs, quicksort3_multiset xs⟩

theorem msort2_spec : IsSorting (@msort2 α _) :=
  fun xs => ⟨msort2_sorted xs, msort2_bag xs⟩

theorem msortBU2_spec : IsSorting (@msortBU2 α _) :=
  fun xs => ⟨msortBU2_sorted xs, msortBU2_bag xs⟩

theorem sorting_algorithms_agree (xs : List α) :
    quicksort xs = insort xs ∧ msort xs = insort xs ∧
      msortBU xs = insort xs ∧ nmsort xs = insort xs :=
  ⟨congrFun (sorting_ext quicksort_spec insort_spec) xs,
    congrFun (sorting_ext msort_spec insort_spec) xs,
    congrFun (sorting_ext msortBU_spec insort_spec) xs,
    congrFun (sorting_ext nmsort_spec insort_spec) xs⟩

end FunctionalDataStructures.Sorting
