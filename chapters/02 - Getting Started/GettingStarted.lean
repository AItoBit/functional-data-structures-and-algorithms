import GettingStarted.Analysis
import GettingStarted.Insertion
import GettingStarted.ElementaryExercises
import GettingStarted.SelectionSort
import GettingStarted.Merge
import GettingStarted.Hybrid
import GettingStarted.Search
import GettingStarted.Bubble
import GettingStarted.Horner
import GettingStarted.Inversions
import GettingStarted.AverageInsertion

/-! CLRS Chapter 2 · Getting Started. -/

namespace CLRS.GettingStarted

/-- Bubblesort's comparison count is the number of position pairs, on every input. -/
theorem bubbleSortCost_eq_pairCapacity {α : Type*} [LinearOrder α] (xs : List α) :
    bubbleSortCost xs = pairCapacity xs.length := by
  have hb := bubbleSortCost_exact xs
  have hp := pairCapacity_double xs.length
  omega

/-- The same count is the maximum number of array shifts that insertion sort
can incur on a permutation of the numbers 1 through n. -/
theorem bubbleSortCost_matches_reverse_insertion_shifts (xs : List Nat) :
    bubbleSortCost xs =
      insertionShiftCount id (((List.range xs.length).map (· + 1)).reverse) := by
  rw [bubbleSortCost_eq_pairCapacity, pairCapacity_closed, insertionShiftCount_eq_inversions]
  simpa only [List.map_id_fun] using (reversedRange_max_inversions xs.length).symm

end CLRS.GettingStarted
