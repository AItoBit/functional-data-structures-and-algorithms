import Quick

open CLRS.Quick

def main : IO Unit := do
  let input : List ℕ := [13,19,9,5,12,8,7,4,21,2,6,11]
  let partition := Core.partition 1 input.length (Core.array input)
  unless partition.1 == 8 do throw (IO.userError "Unexpected partition index")
  IO.println (partition.1, Core.entries partition.2 input.length)
  let result := Core.quicksort 1 input.length (Core.array input)
  let ordered := Core.entries result.1 input.length
  unless ordered == [2,4,5,6,7,8,9,11,12,13,19,21] do
    throw (IO.userError "Unexpected quicksort result")
  IO.println ordered
  let duplicateKeys : List ℕ := [5,2,5,3,2,1,1]
  let equalResult := Equal.quick id 0 duplicateKeys
  unless equalResult == [1,1,2,2,3,5,5] do throw (IO.userError "Unexpected three-way result")
  IO.println equalResult
  let hybrid := Hybrid.run id (fun _ => List.Perm.refl _) 4 input
  unless hybrid.1 == ordered do throw (IO.userError "Unexpected hybrid result")
  IO.println (hybrid.1,hybrid.2)
