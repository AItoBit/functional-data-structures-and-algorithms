import Greedy

open CLRS.Greedy

def main : IO Unit := do
  let (evictions, misses) := Caching.plan 2 ([] : List Nat) [4,2,4,2,4,1,3,4,2,1,3,2]
  IO.println s!"Offline cache: eviction decisions {evictions}, misses {misses}"
  IO.println s!"Water stops: {Water.run 5 14 6 0 [2,4,7,9,12]}"
