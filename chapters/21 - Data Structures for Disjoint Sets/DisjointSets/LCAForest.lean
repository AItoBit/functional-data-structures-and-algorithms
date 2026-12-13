import DisjointSets.LCA
import DisjointSets.Forest

namespace CLRS.DisjointSets.LCA

/-- Finite IDs for the rank/path-compression implementation. Every vertex
of the input tree should have one distinct ID. -/
inductive IndexedTree (n : ℕ) where
  | node (id : Fin n) (children : List (IndexedTree n))

structure Runtime (n : ℕ) where
  forest : Forest.State n
  label : Fin n → Fin n
  black : Fin n → Bool
  work : ℕ

def Runtime.empty (n : ℕ) : Runtime n :=
  ⟨Forest.make n,id,fun _ => false,0⟩

def Runtime.tag (s : Runtime n) (u : Fin n) : Option (Runtime n) := do
  let (f, root, work) ← s.forest.find u
  some { s with forest := f, label := fun a => if a = root then u else s.label a, work := s.work + work }

def Runtime.join (s : Runtime n) (u child : Fin n) : Option (Runtime n) := do
  let (f,work) ← s.forest.union u child
  Runtime.tag { s with forest := f, work := s.work+work } u

def Runtime.paint (s : Runtime n) (u : Fin n) : Runtime n :=
  { s with black := fun a => if a = u then true else s.black a }

structure IdAnswer (n : ℕ) where
  source : Fin n
  target : Fin n
  ancestor : Fin n
  deriving DecidableEq, Repr

def incident (u : Fin n) (qs : List (Fin n × Fin n)) : List (Fin n) :=
  qs.filterMap fun (a,b) =>
    if u = a then some b else if u = b then some a else none

def answerNeighbors (u : Fin n) : List (Fin n) → Runtime n →
    Option (Runtime n × List (IdAnswer n))
  | [], s => some (s,[])
  | v::vs, s =>
    if s.black v then do
      let (f,r,work) ← s.forest.find v
      let (t,as) ← answerNeighbors u vs { s with forest := f, work := s.work+work }
      some (t, ⟨u,v,s.label r⟩::as)
    else answerNeighbors u vs s

/- Initialization allocates all singleton slots; each slot becomes live
at its first DFS visit. Edges consume one rank-union and one ancestor-label
write after descending into the child. -/
mutual
  def walkForest (queries : Fin n → List (Fin n)) (s : Runtime n) :
      IndexedTree n → Option (Runtime n × List (IdAnswer n))
    | .node u children => do
      let s₀ ← s.tag u
      let (s₁,rs) ← walkForestChildren queries s₀ u children
      let (s₂,ws) ← answerNeighbors u (queries u) (s₁.paint u)
      some (s₂,rs++ws)
  termination_by t => sizeOf t
  decreasing_by simp_wf; omega

  def walkForestChildren (queries : Fin n → List (Fin n)) (s : Runtime n) (u : Fin n) :
      List (IndexedTree n) → Option (Runtime n × List (IdAnswer n))
    | [] => some (s,[])
    | (.node v cs)::ts => do
      let (s₁,as) ← walkForest queries s (.node v cs)
      let s₂ ← s₁.join u v
      let (s₃,bs) ← walkForestChildren queries s₂ u ts
      some (s₃,as++bs)
  termination_by ts => sizeOf ts
  decreasing_by all_goals simp_wf; omega
end

/-- Use a prebuilt adjacency index to avoid scanning unrelated pairs.
Work records the concrete forest traversal charges. -/
def offlineForest (t : IndexedTree n) (qs : Fin n → List (Fin n)) :
    Option (Runtime n × List (IdAnswer n)) :=
  walkForest qs (Runtime.empty n) t

/-- Projected active-set count. Unvisited singleton slots aren't live.
Entering a node adds one active set and finishing a child merges it
into the parent, so at each recursive call prior to MAKE-SET there is
one active set per strict ancestor. -/
def activeSets (u : Address) : ℕ := u.length

theorem child_entry_sets (u : Address) (i : ℕ) :
    activeSets (u++[i]) = activeSets u+1 := by simp [activeSets]

theorem make_union_balance (sets children : ℕ) :
    sets+1+children-children = sets+1 := by omega

def operationSchedule : IndexedTree n → List Bool
  | .node _ cs => true :: cs.flatMap (fun t => operationSchedule t ++ [false])
termination_by t => sizeOf t
decreasing_by simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

/-- True records a singleton creation, false an edge union. -/
theorem one_more_make_than_union (t : IndexedTree n) :
    ((operationSchedule t).filter id).length =
      ((operationSchedule t).filter (!·)).length+1 := by
  cases ht : t with
  | node u ts =>
    have child : ∀ t ∈ ts,
        ((operationSchedule t ++ [false]).filter id).length =
        ((operationSchedule t ++ [false]).filter (!·)).length := by
      intro t ht
      have h := one_more_make_than_union t
      simp [List.filter_append,h]
    have equal : ((ts.flatMap (fun t => operationSchedule t ++ [false])).filter id).length =
        ((ts.flatMap (fun t => operationSchedule t ++ [false])).filter (!·)).length := by
      clear ht
      induction ts with
      | nil => simp
      | cons t ts ih =>
        have a := child t (List.mem_cons_self (a := t))
        have b := ih (fun s hs => child s (List.mem_cons_of_mem _ hs))
        simp only [List.filter_append,List.length_append] at a
        simp only [List.flatMap_cons,List.filter_append,List.length_append]
        omega
    rw [operationSchedule.eq_def]
    simp [equal]
termination_by sizeOf t
decreasing_by
  have small := List.sizeOf_lt_of_mem ht
  simp_wf
  omega

end CLRS.DisjointSets.LCA
