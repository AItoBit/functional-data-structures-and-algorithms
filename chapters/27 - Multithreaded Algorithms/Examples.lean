import Multithreaded

open CLRS.Multithreaded

example : ParallelMerge.sort ([8,3,3,1,7] : List ℕ) = [1,3,3,7,8] := by decide

example : Reduction.prefixScan (fun i => i+1 : ℕ → ℕ) 5 = [1,2,6,24,120] := by decide

example : (QuickSort.run (fun path => path.length + 2) [] ([8,3,3,1,7] : List ℕ)).1 =
    [1,3,3,7,8] := by decide
