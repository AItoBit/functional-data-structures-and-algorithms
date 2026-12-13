import GraphAlgorithms

open CLRS.GraphAlgorithms

def main : IO Unit := do
  let g : Representation.Adj 4 := fun
    | 0 => [1,2]
    | 1 => [3]
    | 2 => [3]
    | _ => []
  IO.println s!"BFS distance from 0 to 3 {BFS.distance g 0 3}"
  IO.println s!"Minimum reachable labels {ReachableMinimum.minima g}"
  let cycle : Representation.Adj 3 := fun x => [(x+1)]
  IO.println s!"Checked Euler tour {Euler.checkedTour cycle 0}"
