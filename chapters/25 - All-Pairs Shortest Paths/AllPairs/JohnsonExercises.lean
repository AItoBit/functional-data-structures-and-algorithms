import AllPairs.JohnsonIndexed

namespace CLRS.AllPairs.Johnson

open CLRS.ShortestPaths

def figure252 : List (Arc 6) :=
  [⟨1,0,1⟩,⟨2,1,2⟩,⟨3,0,-4⟩,⟨1,3,2⟩,⟨0,4,-1⟩,
   ⟨4,1,7⟩,⟨3,4,3⟩,⟨5,1,5⟩,⟨5,2,10⟩,⟨2,5,-8⟩]

def figurePotentials : List ℤ := (List.finRange 6).map (potential figure252)

def figureReweighted : List ℤ := figure252.map fun e =>
  e.weight+potential figure252 e.src-potential figure252 e.dst

def figureDistances : Option (List (List (Option ℤ))) :=
  (vectorRun figure252).map fun m => m.toArray.toList.map fun row => row.toArray.toList

set_option maxRecDepth 4096 in
theorem figure_potentials : figurePotentials = [-5,-3,0,-1,-6,-8] := by decide

set_option maxRecDepth 4096 in
theorem figure_reweighted : figureReweighted = [3,5,0,0,0,4,8,0,2,0] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem figure_matrix : figureDistances =
    some [[some 0,some 6,none,some 8,some (-1),none],
          [some (-2),some 0,none,some 2,some (-3),none],
          [some (-5),some (-3),some 0,some (-1),some (-6),some (-8)],
          [some (-4),some 2,none,some 0,some (-5),none],
          [some 5,some 7,none,some 9,some 0,none],
          [some 3,some 5,some 10,some 7,some 2,some 0]] := by decide

theorem augment_nonnegative_walk {es : List (Arc n)} (pos : ∀ a ∈ es, 0 ≤ a.weight)
    {s v : Fin (n+1)} {c : ℤ} {k : ℕ} (path : Bellman.Walk (augment es) s v c k) : 0 ≤ c := by
  induction path with
  | zero => exact le_rfl
  | @step a d k mem prev ih =>
    rcases augment_arc_cases mem with ⟨e,em,rfl⟩ | ⟨v,rfl⟩
    · exact add_nonneg ih (pos e em)
    · exact add_nonneg ih (show (0 : ℤ) ≤ 0 from le_rfl)

theorem augment_nonnegative {es : List (Arc n)} (pos : ∀ a ∈ es, 0 ≤ a.weight) :
    Bellman.NoNegative (augment es) (Fin.last n) :=
  fun _ _ _ _ p => augment_nonnegative_walk pos p

theorem nonnegative_potential_zero {es : List (Arc n)}
    (pos : ∀ a ∈ es, 0 ≤ a.weight) (v : Fin n) : potential es v = 0 := by
  have ok := Bellman.noNegative_success _ _ (augment_nonnegative pos)
  have ex := (Bellman.success_exact _ _ _ ok).1 _ (potential_exact es ok v)
  obtain ⟨⟨k,path⟩,minimal⟩ := ex
  exact le_antisymm (minimal 0 1 (augment_reaches es v)) (augment_nonnegative_walk pos path)

theorem nonnegative_reweight_unchanged {es : List (Arc n)}
    (pos : ∀ a ∈ es, 0 ≤ a.weight) :
    reweight (edgeList es) (potential es) = edgeList es := by
  funext u v w
  simp [reweight,nonnegative_potential_zero pos]

/-- Subtracting the same constant from every edge can reverse path order:
here the constant is the minimum edge weight −3. -/
theorem uniform_shift_counterexample :
    (-3 : ℤ) + 2 < 0 ∧ (0 : ℤ) - (-3) < ((-3 : ℤ)-(-3))+(2-(-3)) := by decide

def hiddenCycle : List (Arc 3) := [⟨1,2,-1⟩,⟨2,1,0⟩]

theorem omitted_source_misses_cycle :
    (Bellman.run hiddenCycle 0).2 = true ∧
    (Bellman.run (augment hiddenCycle) (Fin.last 3)).2 = false := by decide

def AsPotential (es : List (Arc n)) (s : Fin n) (v : Fin n) : ℤ :=
  ((Bellman.run es s).1 v).getD 0

def ReachesAll (es : List (Arc n)) (s : Fin n) : Prop :=
  ∀ v, ∃ d k, Bellman.Walk es s v d k

theorem ordinary_potential_feasible (es : List (Arc n)) (s : Fin n) (reach : ReachesAll es s)
    (ok : (Bellman.run es s).2 = true) : Feasible (edgeList es) (AsPotential es s) := by
  rintro u v c ⟨a,ma,rfl,rfl,rfl⟩
  let d := (Bellman.run es s).1
  have someVal (v : Fin n) : d v = some (AsPotential es s v) := by
    have complete := (Bellman.success_exact es s v ok).2
    cases ex : d v with
    | none => exact ((complete.mp ex) (reach v)).elim
    | some x => simp [AsPotential,show (Bellman.run es s).1 v = some x from ex]
  have complete := Bellman.check_stable es d ok a ma (AsPotential es s a.src)
    ⟨_,someVal _,le_rfl⟩
  rw [someVal] at complete
  exact (Bellman.upper_some _ _).mp complete

/-- Exercise 25.3-6. Strong connectivity implies ReachesAll for any
source, so the extra source may be omitted under that hypothesis. -/
def runFrom (es : List (Arc n)) (s : Fin n) : Option (Matrix n) :=
  if (Bellman.run es s).2 then
    let h := AsPotential es s
    let a := reweightedAdj es h
    some (fun u v => (dijkstraOption a u v).map fun d => d+h v-h u)
  else none

theorem runFrom_failure (es : List (Arc n)) (s : Fin n) (reach : ReachesAll es s) :
    runFrom es s = none ↔ Negative es := by
  have h : (Bellman.run es s).2 = false ↔ Negative es := by
    rw [Bellman.failure_iff]
    exact ⟨fun ⟨v,_,d,k,p,neg⟩ => ⟨v,d,k,p,neg⟩,
      fun ⟨v,d,k,p,neg⟩ => ⟨v,reach v,d,k,p,neg⟩⟩
  rw [← h]
  cases q : (Bellman.run es s).2 <;> simp [runFrom,q]

theorem runFrom_correct (es : List (Arc n)) (s : Fin n) (reach : ReachesAll es s)
    (d : Matrix n) (success : runFrom es s = some d) :
    ∀ u v, Exact (edgeList es) u v (d u v) := by
  unfold runFrom at success
  split at success
  · rename_i ok
    cases success
    intro u v
    let h := AsPotential es s
    have nn := (feasible_iff_nonnegative _ _).1 (ordinary_potential_feasible es s reach ok)
    have p := dijkstra_exact (reweightedAdj es h)
      (by rw [reweightedAdj_relation]; exact nn) u v
    rw [reweightedAdj_relation] at p
    exact exact_unweight h p
  · contradiction

end CLRS.AllPairs.Johnson
