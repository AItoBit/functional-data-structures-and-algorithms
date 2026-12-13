import GraphAlgorithms.BFSPaths

namespace CLRS.GraphAlgorithms.BFS

/-- Figure 22.2 uses vertices 1 through 6; the executable representation
uses their indices 0 through 5. -/
def figure22_2 : Adj 6 := fun v =>
  match v.val with
  | 0 => [1,3]
  | 1 => [4]
  | 2 => [5,4]
  | 3 => [1]
  | 4 => [3]
  | _ => [5]

/-- The order of vertices is r,s,t,u,v,w,x,y. -/
def figure22_3 (reverseWX : Bool := false) : Adj 8 := fun v =>
  match v.val with
  | 0 => [1,4]
  | 1 => [5,0]
  | 2 => [3,6,5]
  | 3 => [2,6,7]
  | 4 => [0]
  | 5 => if reverseWX then [6,2,1] else [2,6,1]
  | 6 => [2,3,5,7]
  | _ => [3,6]

def distances (g : Adj n) (s : Fin n) : List (Option ℕ) :=
  (List.finRange n).map (distance g s)

def parents (g : Adj n) (s : Fin n) : List (Option ℕ) :=
  (List.finRange n).map fun v => (parent g s v).map Fin.val

theorem exercise_22_2_1 :
    distances figure22_2 2 = [none,some 3,some 0,some 2,some 1,some 1] ∧
    parents figure22_2 2 = [none,some 3,none,some 4,some 2,some 2] := by decide

theorem exercise_22_2_2 :
    distances (figure22_3 false) 3 = [some 4,some 3,some 1,some 0,some 5,some 2,some 1,some 1] ∧
    parents (figure22_3 false) 3 = [some 1,some 5,some 3,none,some 0,some 2,some 3,some 3] := by decide

theorem parent_order_can_change :
    distances (figure22_3 false) 1 = distances (figure22_3 true) 1 ∧
    parent (figure22_3 false) 1 3 = some 2 ∧ parent (figure22_3 true) 1 3 = some 6 := by decide

/-- The graph is s→a,b and a,b→c,d. All permutations of the three
nontrivial adjacency lists are covered by the Boolean switches. -/
def counterexampleGraph (sOrder aOrder bOrder : Bool) : Adj 5 := fun v =>
  match v.val with
  | 0 => if sOrder then [2,1] else [1,2]
  | 1 => if aOrder then [4,3] else [3,4]
  | 2 => if bOrder then [4,3] else [3,4]
  | _ => []

theorem exercise_22_2_6 (sOrder aOrder bOrder : Bool) :
    distances (counterexampleGraph sOrder aOrder bOrder) 0 =
      [some 0,some 1,some 1,some 2,some 2] ∧
    Edge (counterexampleGraph sOrder aOrder bOrder) 1 3 ∧
    Edge (counterexampleGraph sOrder aOrder bOrder) 2 4 ∧
    ¬(parent (counterexampleGraph sOrder aOrder bOrder) 0 3 = some 1 ∧
      parent (counterexampleGraph sOrder aOrder bOrder) 0 4 = some 2) := by
  cases sOrder <;> cases aOrder <;> cases bOrder <;> unfold Edge <;> decide

end CLRS.GraphAlgorithms.BFS
