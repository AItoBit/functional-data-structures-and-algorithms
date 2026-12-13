import Heap

open CLRS.Heap

def main : IO Unit := do
  let values : List ℕ := [5,13,2,25,7,17,20,8,4]
  let sorted := Sort.toList values.length (Sort.heapsort values.length (Sort.fromList values))
  unless sorted == [2,4,5,7,8,13,17,20,25] do
    throw (IO.userError "Unexpected heapsort result")
  IO.println sorted
  let merged := Merge.run [[1,3,7],[1,2],[],[4,9]]
  unless merged == [1,1,2,3,4,7,9] do
    throw (IO.userError "Unexpected merge result")
  IO.println merged
