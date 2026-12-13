import AllPairs

open CLRS.AllPairs

def printable (d : MinPlus.Dist) : Option ℤ := WithTop.recTopCoe none some d

def main : IO Unit := do
  let floyd := Floyd.figureStages.getLast?
  let johnson := Johnson.figureDistances
  let minPlus := MinPlus.figureFast.getLast?.map (List.map (List.map printable))
  unless floyd == johnson && floyd == minPlus do
    throw (IO.userError "Figure 25.2 implementations disagree")
  IO.println s!"Figure 25.2 distance matrix, checked across all three implementations {repr floyd}"
