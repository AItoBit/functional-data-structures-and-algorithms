import FibHeap

open CLRS.FibHeap

def main : IO Unit := do
  let h := ((Heap.empty.insert 0 (7 : ℤ)).insert 1 4).insert 2 9
  let extracted := h.extractMin.map fun (p, rest) => (p.key, rest.keys)
  IO.println s!"Extract min and remaining keys {extracted}"
  IO.println s!"Cuts after successive decreases {Updates.exampleCuts}"
  let chain := Heap.singletonTree
    (.node 0 (0 : ℤ) false [.node 1 4 false [.node 2 6 false [], .node 3 8 false []]])
  IO.println s!"Keys after lowering and deleting {((Updates.deleteViaMinimum chain 0 [0,0]).map Heap.keys)}"
