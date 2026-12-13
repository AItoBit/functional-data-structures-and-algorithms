import OrderStats

open CLRS.OrderStats

def main : IO Unit := do
  let keys := [3, 2, 9, 0, 7, 5, 4, 8, 6, 1]
  unless Extrema.both keys == some (0, 9, 13) do
    throw (IO.userError "Unexpected minimum, maximum, or comparison count")
  unless (Tournament.second 0 keys).map Prod.fst == some 1 do
    throw (IO.userError "Unexpected second-smallest key")
  unless Det.select 5 [4, 1, 2, 1, 9, 0, 3] 2 == some 1 do
    throw (IO.userError "Unexpected selection result with duplicate keys")
  unless Det.select 7 keys 6 == some 6 do
    throw (IO.userError "Unexpected selection result with groups of seven")
  unless (Exercises.lowerMedian id (fun x => x + 3) 3).1 == 2 do
    throw (IO.userError "Unexpected median of the two sorted arrays")
  IO.println "All five order-statistic examples passed."
