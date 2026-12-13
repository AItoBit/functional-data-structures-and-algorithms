import MaximumFlow.EdmondsKarp

namespace CLRS.MaximumFlow.Edmonds

/-- Figure 26.1(a), numbering the vertices as s, v₁, v₂, v₃, v₄, t. -/
def puckCapacity (u v : Fin 6) : ℤ :=
  match u.val,v.val with
  | 0,1 => 16
  | 0,2 => 13
  | 1,3 => 12
  | 2,1 => 4
  | 2,4 => 14
  | 3,2 => 9
  | 3,5 => 20
  | 4,3 => 7
  | 4,5 => 4
  | _,_ => 0

/-- Report one BFS tie-breaking order for Exercise 26.2-3.
Each entry gives an augmenting path and the amount sent along it. -/
def puckPaths : ℕ → Flow 6 → List (List ℕ × ℤ)
  | 0, _ => []
  | k+1, f =>
    match select puckCapacity f 0 5 with
    | none => []
    | some (xs,e) =>
      let amount := residual puckCapacity f e.1.1 e.1.2
      let nextFlow := augment puckCapacity f amount (pathArcs 0 xs)
      ((0 :: xs.map Fin.val),amount) :: puckPaths k nextFlow

example : puckPaths 4 (fun _ _ => 0) =
    [([0,1,3,5],12),([0,2,4,5],4),([0,2,4,3,5],7)] := by decide

/-- The selected augmentations send 23 units in total. -/
example : ((puckPaths 4 (fun _ _ => 0)).map Prod.snd).sum = 23 := by decide

end CLRS.MaximumFlow.Edmonds
