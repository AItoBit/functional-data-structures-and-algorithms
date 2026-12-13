import ApproximationAlgorithms

open CLRS.ApproximationAlgorithms

/-- info: 12 -/
#guard_msgs in
#eval SubsetSum.solve (1/10) 12 [3,7,9]

/-- info: 2 -/
#guard_msgs in
#eval (SetCover.greedy ([{1,2},{2,3},{3,4}] : List (Finset ℕ)) {1,2,3,4}).length
