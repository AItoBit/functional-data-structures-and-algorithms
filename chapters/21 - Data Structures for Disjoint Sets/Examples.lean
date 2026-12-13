import DisjointSets

open CLRS.DisjointSets

def main : IO Unit := do
  IO.println s!"Weighted-list representatives {WeightedList.findSet WeightedList.exerciseState 2}, {WeightedList.findSet WeightedList.exerciseState 9}"
  IO.println s!"Off-line minimum extraction slots and keys {Offline.exercise}"
  IO.println s!"Connected-component labels after the final edge {(Components.exercise.getLast?).getD []}"
  let t : LCA.Tree := .node [.node [.node [], .node []], .node []]
  IO.println s!"Offline LCA answers {repr (LCA.offline t [([0,0],[0,1]),([0,1],[1])])}"
