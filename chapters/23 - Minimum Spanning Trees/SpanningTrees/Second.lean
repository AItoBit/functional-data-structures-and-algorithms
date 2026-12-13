import SpanningTrees.AlternativeConnectivity

namespace CLRS.SpanningTrees.Problems

def updateMax (previous : Option Edge) (e : Edge) : Option Edge :=
  match previous with
  | none => some e
  | some p => some (if p.weight ≤ e.weight then e else p)

/-- For a tree, skipping the parent is sufficient. Each rooted walk
propagates the maximum edge weight on its path from the source. -/
def pathMaxRow (adj : ℕ → List Edge) (fuel u : ℕ)
    (parent : Option ℕ) (best : Option Edge) : List (ℕ × Option Edge) :=
  match fuel with
  | 0 => [(u,best)]
  | d+1 => (u,best) :: (adj u).flatMap fun e =>
    let v := other e u
    if parent == some v then []
    else pathMaxRow adj d v (some u) (updateMax best e)

def adjacency (n : ℕ) (es : List Edge) : Array (List Edge) :=
  es.foldl (fun rows e =>
    let rows := rows.modify e.src (e :: ·)
    rows.modify e.dst (e :: ·)) (Array.replicate n [])

def maxPaths (n : ℕ) (tree : List Edge) : Array (Array (Option Edge)) :=
  let rows := adjacency n tree
  ((List.range n).map fun u =>
    let row := pathMaxRow (fun x => rows[x]?.getD []) n u none none
    row.foldl (fun a (v,e) => a.setIfInBounds v e) (Array.replicate n none)).toArray

def swaps (n : ℕ) (g t : List Edge) : List (List Edge) :=
  let rows := maxPaths n t
  (g.filter fun e => !t.contains e).filterMap fun e =>
    let row := rows[e.src]?.getD #[]
    (row[e.dst]?.getD none).map fun f => e :: t.erase f

def chooseLighter (chosen : Option (List Edge)) (t : List Edge) : Option (List Edge) :=
  match chosen with
  | none => some t
  | some q => some (if weight t ≤ weight q then t else q)

def secondBest (n : ℕ) (g t : List Edge) : Option (List Edge) :=
  (swaps n g t).foldl chooseLighter none

theorem updateMax_some {curr : Option Edge} {e chosen : Edge}
    (h : updateMax curr e = some chosen) :
    e.weight ≤ chosen.weight ∧ (∀ p, curr = some p → p.weight ≤ chosen.weight) := by
  cases curr with
  | none =>
    simp [updateMax] at h
    subst chosen
    simp
  | some p =>
    by_cases q : p.weight ≤ e.weight
    · simp [updateMax,q] at h
      subst chosen
      simp [q]
    · simp [updateMax,q] at h
      subst chosen
      exact ⟨le_of_not_ge q, by simp⟩

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

def isSpanningTree (n : ℕ) (es : List Edge) : Bool :=
  connected n es && es.all fun e => !(connected n (es.erase e))

def allTrees (n : ℕ) (g : List Edge) : List (List Edge) :=
  (subsets g).filter (isSpanningTree n)

def secondExample : List Edge :=
  [⟨0,1,1⟩,⟨0,2,2⟩,⟨0,3,3⟩,⟨1,2,4⟩,⟨1,3,5⟩]

/-- Concrete distinct-edge weights can still give two second-best trees.
We check all subsets of the five input edges. -/
theorem tied_runner_up :
    (secondExample.map Edge.weight).Nodup ∧
    ((allTrees 4 secondExample).filter fun t => weight t = 6).length = 1 ∧
    ((allTrees 4 secondExample).filter fun t => weight t < 8).length = 1 ∧
    ((allTrees 4 secondExample).filter fun t => weight t = 8).length = 2 := by decide

theorem second_example_weight :
    (secondBest 4 secondExample (secondExample.take 3)).map weight = some 8 := by decide

end CLRS.SpanningTrees.Problems
