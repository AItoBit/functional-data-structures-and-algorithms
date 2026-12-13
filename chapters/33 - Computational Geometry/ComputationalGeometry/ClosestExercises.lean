import ComputationalGeometry.ClosestFast
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace CLRS.ComputationalGeometry.Closest

variable {K : Type} [LinearOrder K]

/-- Exercise 33.4-1. Assigning every on-line point to the left can fail to
bisect the input, even if the orientation of the vertical line is free. -/
theorem covertical_one_side (xs : List (Point K)) (x cut : K)
    (col : ∀ p ∈ xs, p.1=x) :
    xs.filter (fun p => decide (p.1≤cut)) = xs ∨
      xs.filter (fun p => decide (p.1≤cut)) = [] := by
  by_cases h : x≤cut
  · exact Or.inl (List.filter_eq_self.mpr fun p hp => by simp [col p hp,h])
  · exact Or.inr (List.filter_eq_nil_iff.mpr fun p hp => by simp [col p hp,h])

/-- The balanced split uses occurrence positions, even for covertical input. -/
theorem split_sizes (xs : List (Point K)) :
    (xs.take ((xs.length+1)/2)).length = (xs.length+1)/2 ∧
      (xs.drop ((xs.length+1)/2)).length = xs.length/2 := by
  simp only [List.length_take,List.length_drop]
  omega

end CLRS.ComputationalGeometry.Closest
