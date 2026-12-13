import VEB

open CLRS.VEB

def main : IO Unit := do
  let t := [2,3,4,5,7,14,15].foldl (VanEmdeBoas.insertSet 4) .empty
  IO.println s!"Minimum {VanEmdeBoas.minimum t}, maximum {VanEmdeBoas.maximum t}"
  IO.println s!"Successor of 7 {VanEmdeBoas.successor 4 t 7}, predecessor of 14 {VanEmdeBoas.predecessor 4 t 14}"
  let t := VanEmdeBoas.eraseSet 4 t 2
  IO.println s!"Minimum after deleting 2 {VanEmdeBoas.minimum t}"
