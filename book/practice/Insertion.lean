import Role.Algorithms

/-!
Try this file from the Chapter 1 Lake directory. Change the pending list,
predict the first successful fuel budget and test both neighboring budgets.
The last example uses the general theorem on the original lists.
-/
open CLRS.Role

#eval run insertionStep 3 ([3, 1, 3], ([] : List Nat))
#eval run insertionStep 4 ([3, 1, 3], ([] : List Nat))

example : run insertionStep 3 ([3, 1, 3], ([] : List Nat)) = none := by
  simp [run, insertionStep, List.merge]

example : run insertionStep 4 ([3, 1, 3], ([] : List Nat)) = some [1, 3, 3] := by
  simp [run, insertionStep, List.merge]

example : ∃ ys, run insertionStep 4 ([3, 1, 3], ([] : List Nat)) = some ys ∧
    SortingProblem [3, 1, 3] ys :=
  insertionRun [3, 1, 3] [] List.Pairwise.nil

#print axioms CLRS.Role.insertionRun
