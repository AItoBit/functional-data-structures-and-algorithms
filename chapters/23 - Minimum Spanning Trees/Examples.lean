import SpanningTrees

open CLRS.SpanningTrees

def main : IO Unit := do
  let (k,p,kw,pw) := WorkedExamples.figureResult
  IO.println s!"Kruskal edges {k}, total weight {kw}"
  IO.println s!"Prim edges {p}, total weight {pw}"
