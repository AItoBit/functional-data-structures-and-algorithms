import Linear.CountCyclePlan

namespace CLRS.Linear.Count

def exerciseInput : List (Fin 7) := [6,0,2,0,1,3,4,6,1,3,2]

theorem exercise_histogram :
    counts id exerciseInput = [2,2,2,2,1,0,2] ∧
    (prefixTable id exerciseInput).toList = [0,2,4,6,8,9,9,11] := by decide +kernel

theorem exercise_placements :
    positions id exerciseInput =
      [(5,2),(7,3),(3,1),(10,6),(8,4),(6,3),(2,1),(1,0),(4,2),(0,0),(9,6)] ∧
    sort id exerciseInput = [0,0,1,1,2,2,3,3,4,6,6] := by decide +kernel

/-- Reading downward output positions in increasing order reverses the
equal-key records for forward iteration. -/
def forwardSort (key : α → Fin k) (xs : List α) := sort key xs.reverse

theorem forward_correct (key : α → Fin k) (xs : List α) :
    (forwardSort key xs).Perm xs ∧ (forwardSort key xs).Pairwise (fun a b => key a ≤ key b) :=
  ⟨(sort_perm key xs.reverse).trans (List.reverse_perm _),sort_sorted key xs.reverse⟩

theorem forward_reverses (key : α → Fin k) (xs : List α) (j : Fin k) :
    (forwardSort key xs).filter (fun x => decide (key x = j)) =
      (xs.filter fun x => decide (key x = j)).reverse := by
  rw [forwardSort,filter_sort,List.filter_reverse]

theorem forward_unstable :
    let key : Fin 1 × ℕ → Fin 1 := Prod.fst
    forwardSort key [(0,1),(0,2)] = [(0,2),(0,1)] := by decide +kernel

theorem unstable_radix :
    let A : ℕ → ℕ := fun i => [2,3,1][i]?.getD 0
    let B := (binaryLoop (fun x => decide (x % 2 = 1)) A 3).2
    let C := (binaryLoop (fun x => decide (2 ≤ x)) B 3).2
    entries C 3 = [1,3,2] := by decide +kernel

theorem cycle_unstable :
    let A : ℕ → Fin 2 × ℕ := fun i => [(1,0),(0,1),(0,2)][i]?.getD (0,0)
    entries (cycleSort Prod.fst A 3).2.1 3 = [(0,2),(0,1),(1,0)] := by decide +kernel

end CLRS.Linear.Count
