import Augment.CountBackend
import Augment.CountChordSort

namespace CLRS.Augment.CountPairs

variable {α : Type*} [LinearOrder α]

/-- Count chord intersections in a given cyclic endpoint order. Work measures
the rank-tree sweep following the opening-endpoint sort. -/
def countChords (xs : List (Chord α)) : ℕ × ℕ := countIntersections (backend α) xs

theorem countChords_spec (xs : List (Chord α)) (distinct : (endpoints xs).Nodup)
    (proper : ∀ x ∈ xs, x.lo < x.hi) :
    (countChords xs).1 = chordPairs xs ∧
      (countChords xs).2 ≤ xs.length * (6 * Nat.log 2 (xs.length+1) + 6) :=
  countIntersections_spec (backend α) xs distinct proper

theorem chord_example :
    (countChords ([⟨1,4⟩,⟨2,5⟩,⟨3,6⟩] : List (Chord Nat))).1 = 3 := by
  rw [(countChords_spec _ (by decide) (by simp)).1]
  decide

theorem inversion_example : (countInversions [2,3,8,6,1]).1 = 5 := by decide

end CLRS.Augment.CountPairs
