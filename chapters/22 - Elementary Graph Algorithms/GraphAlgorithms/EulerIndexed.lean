import GraphAlgorithms.Euler
import GraphAlgorithms.Representation

namespace CLRS.GraphAlgorithms.Euler

open Representation

/-- Store unused outgoing arcs directly at the vertex. Each descent pops
one arc and each backtrack moves one vertex to the finished circuit. -/
def indexedStack : ℕ → Vector (List (Fin n)) n → List (Fin n) →
    List (Fin n) → List (Fin n) × ℕ
  | 0, _, _, out => (out,0)
  | _+1, _, [], out => (out,0)
  | fuel+1, a, u::stack, out =>
    let next :=
      match a.get u with
      | [] => indexedStack fuel a stack (u::out)
      | v::tail => indexedStack fuel (a.set u tail u.isLt) (v::u::stack) out
    (next.1,next.2+1)

theorem indexed_steps (fuel : ℕ) (a : Vector (List (Fin n)) n) (stack out : List (Fin n)) :
    (indexedStack fuel a stack out).2 ≤ fuel := by
  induction fuel generalizing a stack out with
  | zero => rfl
  | succ f ih =>
    cases stack with
    | nil => simp [indexedStack]
    | cons u stack =>
      cases h : a.get u with
      | nil => simpa [indexedStack,h] using Nat.succ_le_succ (ih a stack (u::out))
      | cons v tail =>
        simpa [indexedStack,h] using Nat.succ_le_succ (ih (a.set u tail u.isLt) (v::u::stack) out)

def indexedTour (g : Adj n) (start : Fin n) : List (Fin n) × ℕ :=
  indexedStack (2*(edges g).length+2) (Vector.ofFn g) [start] []

theorem indexedTour_steps (g : Adj n) (start : Fin n) :
    (indexedTour g start).2 ≤ 2*(edges g).length+2 := indexed_steps _ _ _ _

def numericEdges (g : Adj n) : List Edge :=
  (edges g).map fun (a,b) => (a.val,b.val)

/-- Check the indexed walk using the chapter's finite walk specification. -/
def checkedTour (g : Adj n) (start : Fin n) : Option (List ℕ) :=
  let keys := (indexedTour g start).1.map Fin.val
  if isTour start.val (numericEdges g) keys then some keys else none

theorem checkedTour_sound (g : Adj n) (start : Fin n) (vs : List ℕ)
    (out : checkedTour g start = some vs) :
    Walk start.val (arcs vs) start.val ∧ (arcs vs).Perm (numericEdges g) := by
  unfold checkedTour at out
  dsimp only at out
  split at out
  · rename_i h
    obtain rfl := Option.some.inj out
    exact isTour_sound _ _ _ h
  · contradiction

/-- Use one arc in each direction for every undirected edge. -/
def doubled (es : List Edge) : List Edge := es ++ es.map Prod.swap

theorem doubled_balanced (es : List Edge) (v : ℕ) :
    In v (doubled es) = Out v (doubled es) := by
  simp [doubled,In,Out,List.filter_map,Function.comp_def,Nat.add_comm]

/-- Every undirected edge can be traversed once in each direction, under
the usual connectedness condition from the starting vertex. -/
theorem undirected_twice (es : List Edge) (root : ℕ) (h : ReachesEdges (doubled es) root) :
    ∃ tour, Walk root tour root ∧ tour.Perm (doubled es) :=
  (euler_iff _ _ h).mpr (doubled_balanced es)

end CLRS.GraphAlgorithms.Euler
