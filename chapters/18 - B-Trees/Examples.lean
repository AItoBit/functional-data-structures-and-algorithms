import BTrees

open CLRS.BTrees.Insertion
set_option maxRecDepth 4096

def main : IO Unit := do
  IO.println s!"Exercise 18.2-1 pre-insertion snapshots {exerciseSnapshots}"
  IO.println s!"Final pages in preorder {exerciseFinal}"
  IO.println s!"Pages after inserting 1 through 31 {nodeCount (ascending 31).2}"
