import ShortestPaths.DijkstraTree
import Mathlib.Data.Fin.VecNotation

namespace CLRS.ShortestPaths.Dijkstra

/-- Figure 24.2 with vertex indices in order s,t,x,y,z. -/
def figure242 : Adj 5 :=
  ![[(1,3),(3,5)], [(2,6),(3,2)], [(4,2)],
    [(1,1),(2,4),(4,6)], [(0,3),(2,7)]]

structure Snapshot (n : ℕ) where
  settled : List (Fin n)
  distances : List (WithTop ℤ)
  predecessors : List (Option (Fin n))
  deriving DecidableEq, Repr

def snapshot (settled : List (Fin n)) (p : Certificate n) : Snapshot n :=
  ⟨settled,(List.finRange n).map p.dist,(List.finRange n).map p.parent⟩

def trace (g : Adj n) : ℕ → List (Fin n) → Certificate n → List (Fin n) → List (Snapshot n)
  | 0, _, p, settled => [snapshot settled p]
  | k+1,q,p,settled =>
    snapshot settled p ::
      match pop p.dist q with
      | none => []
      | some (u,us) =>
        trace g k us (markedRow g (setRank p u (n-q.length)) u) (settled++[u])

def figure242From (s : Fin 5) : List (Snapshot 5) :=
  trace figure242 5 (List.finRange 5) (blank s) []

def finite (x : ℤ) : WithTop ℤ := x

theorem figure242_trace_s :
    figure242From 0 =
      [⟨[],[0,⊤,⊤,⊤,⊤],[none,none,none,none,none]⟩,
       ⟨[0],[0,finite 3,⊤,finite 5,⊤],[none,some 0,none,some 0,none]⟩,
       ⟨[0,1],[0,finite 3,finite 9,finite 5,⊤],[none,some 0,some 1,some 0,none]⟩,
       ⟨[0,1,3],[0,finite 3,finite 9,finite 5,finite 11],[none,some 0,some 1,some 0,some 3]⟩,
       ⟨[0,1,3,2],[0,finite 3,finite 9,finite 5,finite 11],[none,some 0,some 1,some 0,some 3]⟩,
       ⟨[0,1,3,2,4],[0,finite 3,finite 9,finite 5,finite 11],[none,some 0,some 1,some 0,some 3]⟩] := by
  decide

theorem figure242_trace_z :
    figure242From 4 =
      [⟨[],[⊤,⊤,⊤,⊤,0],[none,none,none,none,none]⟩,
       ⟨[4],[finite 3,⊤,finite 7,⊤,0],[some 4,none,some 4,none,none]⟩,
       ⟨[4,0],[finite 3,finite 6,finite 7,finite 8,0],[some 4,some 0,some 4,some 0,none]⟩,
       ⟨[4,0,1],[finite 3,finite 6,finite 7,finite 8,0],[some 4,some 0,some 4,some 0,none]⟩,
       ⟨[4,0,1,2],[finite 3,finite 6,finite 7,finite 8,0],[some 4,some 0,some 4,some 0,none]⟩,
       ⟨[4,0,1,2,3],[finite 3,finite 6,finite 7,finite 8,0],[some 4,some 0,some 4,some 0,none]⟩] := by
  decide

theorem figure242_check_s : checkCertificate figure242 0 (dijkstraTree figure242 0) = true := by decide
theorem figure242_check_z : checkCertificate figure242 4 (dijkstraTree figure242 4) = true := by decide

end CLRS.ShortestPaths.Dijkstra
