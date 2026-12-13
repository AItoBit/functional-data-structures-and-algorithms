import ShortestPaths

open CLRS.ShortestPaths

def main : IO Unit := do
  let es : List (Bellman.Arc 3) := [⟨0,1,4⟩,⟨0,2,7⟩,⟨1,2,-2⟩]
  let (d,ok) := Bellman.run es 0
  IO.println s!"Bellman–Ford successful {ok}, distances {(List.finRange 3).map d}"
  let cycle : List (Bellman.Arc 2) := [⟨0,1,1⟩,⟨1,0,3⟩]
  IO.println s!"Exact min–max value for a two-vertex cycle {repr (Karp.karp cycle 0)}"
