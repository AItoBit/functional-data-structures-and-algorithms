import Multithreaded

open CLRS.Multithreaded

/-- info: [1, 3, 3, 7, 8] -/
#guard_msgs in
#eval ParallelMerge.sort ([8,3,3,1,7] : List ℕ)

/-- info: [1, 2, 6, 24, 120] -/
#guard_msgs in
#eval Reduction.prefixScan (fun i => i+1 : ℕ → ℕ) 5

/-- info: [1, 3, 3, 7, 8] -/
#guard_msgs in
#eval (QuickSort.run (fun path => path.length + 2) [] ([8,3,3,1,7] : List ℕ)).1
