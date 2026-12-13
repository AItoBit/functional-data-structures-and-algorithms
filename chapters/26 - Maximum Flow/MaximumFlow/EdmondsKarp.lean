import MaximumFlow.EdmondsPath
import MaximumFlow.Augment
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Prod

namespace CLRS.MaximumFlow.Edmonds

open CLRS.GraphAlgorithms.BFS

abbrev Flow (n : ℕ) := Matrix (Fin n) ℤ

/-- Executable residual adjacency. This reference constructs a row by
filtering the finite vertex set. Sparse textbook bounds count indexed
operations on adjacency lists, rather than these dense row probes. -/
def residualGraph (c f : Flow n) : Digraph n :=
  fun u => (List.finRange n).filter fun v => decide (0 < residual c f u v)

@[simp] theorem residual_edge (c f : Flow n) (u v : Fin n) :
    Edge (residualGraph c f) u v ↔ 0 < residual c f u v := by
  simp [Edge,residualGraph]

def originalArcs (c : Flow n) : Finset (Arc n) :=
  Finset.univ.filter fun p => 0 < c p.1 p.2

def allowedArcs (c : Flow n) : Finset (Arc n) :=
  originalArcs c ∪ (originalArcs c).image Prod.swap

theorem allowedArcs_card (c : Flow n) :
    (allowedArcs c).card ≤ 2 * (originalArcs c).card := by
  have a := Finset.card_union_le (originalArcs c) ((originalArcs c).image Prod.swap)
  have b := Finset.card_image_le (s := originalArcs c) (f := Prod.swap)
  unfold allowedArcs
  omega

theorem residual_supported {c f : Flow n} {s t : Fin n} (feas : Feasible c f s t)
    {u v : Fin n} (edge : Edge (residualGraph c f) u v) : (u,v) ∈ allowedArcs c := by
  have pos := (residual_edge c f u v).mp edge
  by_cases a : 0 < c u v
  · exact Finset.mem_union.mpr (.inl (by simp [originalArcs,a]))
  · have b : 0 < c v u := by
      have n := feas.nonneg u v
      have b := feas.capacity v u
      unfold residual at pos
      omega
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨(v,u), by simp [originalArcs,b], rfl⟩))

theorem residual_update (c f : Flow n) (d : ℤ) {s : Fin n} {xs : List (Fin n)}
    (nd : (s::xs).Nodup) (u v : Fin n) :
    residual c (augment c f d (pathArcs s xs)) u v =
      residual c f u v - orientedShift d (pathArcs s xs) u v +
         orientedShift d (pathArcs s xs) v u := by
  have h := antisym_change c f d (pathArcs s xs) (fun _ _ h => pathArcs_noReverse nd h) u v
  unfold residual augment
  omega

theorem residual_transition (c f : Flow n) (d : ℤ) {s : Fin n} {xs : List (Fin n)}
    (nd : (s::xs).Nodup) (nonneg : 0 ≤ d)
    (adv : ∀ a b, (a,b) ∈ pathArcs s xs →
      ∃ k, distance (residualGraph c f) s a = some k ∧ distance (residualGraph c f) s b = some (k+1)) :
    Transition s (residualGraph c f) (residualGraph c (augment c f d (pathArcs s xs))) := by
  intro u v edge no
  apply adv
  by_contra absent
  have eq := residual_update c f d nd u v
  have bad := (residual_edge _ _ _ _).mp edge
  have old := not_lt.mp (fun h => no ((residual_edge _ _ _ _).mpr h))
  have noReverse : orientedShift d (pathArcs s xs) v u = 0 := by
    simp [orientedShift,absent]
  have yes : 0 ≤ orientedShift d (pathArcs s xs) u v := by
    unfold orientedShift; split <;> omega
  omega

/-- Choose an arc attaining the bottleneck, keeping the first such arc. -/
def leastArc (r : Fin n → Fin n → ℤ) : List (Arc n) → Option (Arc n)
  | [] => none
  | e :: es =>
    some (match leastArc r es with
      | none => e
      | some a => if r e.1 e.2 ≤ r a.1 a.2 then e else a)

theorem leastArc_sound {r : Fin n → Fin n → ℤ} {es : List (Arc n)} {a : Arc n}
    (eq : leastArc r es = some a) :
    a ∈ es ∧ ∀ e ∈ es, r a.1 a.2 ≤ r e.1 e.2 := by
  induction es generalizing a with
  | nil => simp [leastArc] at eq
  | cons e es ih =>
    cases h : leastArc r es with
    | none =>
      cases es with
      | nil =>
        simp [leastArc] at eq
        subst a
        simp
      | cons f fs => simp [leastArc] at h
    | some b =>
      obtain ⟨mem, least⟩ := ih h
      by_cases le : r e.1 e.2 ≤ r b.1 b.2
      · simp [leastArc,h,le] at eq
        subst a
        refine ⟨by simp, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact le.trans (least _ hz)
      · simp [leastArc,h,le] at eq
        subst a
        refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_of_not_ge le
        · exact least _ hz

def select (c f : Flow n) (s t : Fin n) : Option (List (Fin n) × Event n) := do
  let g := residualGraph c f
  let len ← distance g s t
  let tail ← route g s len t
  let arc ← leastArc (residual c f) (pathArcs s tail)
  let d ← distance g s arc.1
  pure (tail,(arc,d))

structure ChoiceSpec (c f : Flow n) (s t : Fin n) (xs : List (Fin n)) (e : Event n) : Prop where
  endAt : pathEnd s xs = t
  simple : (s::xs).Nodup
  positive : ∀ u v, (u,v) ∈ pathArcs s xs → 0 < residual c f u v
  advances : ∀ u v, (u,v) ∈ pathArcs s xs →
    ∃ k, distance (residualGraph c f) s u = some k ∧ distance (residualGraph c f) s v = some (k+1)
  chosen : e.1 ∈ pathArcs s xs
  least : ∀ u v, (u,v) ∈ pathArcs s xs →
    residual c f e.1.1 e.1.2 ≤ residual c f u v
  level : distance (residualGraph c f) s e.1.1 = some e.2

theorem selection_sound {c f : Flow n} {s t : Fin n} {xs : List (Fin n)} {e : Event n}
    (eq : select c f s t = some (xs,e)) : ChoiceSpec c f s t xs e := by
  cases h : distance (residualGraph c f) s t with
  | none => simp [select,h] at eq
  | some d =>
    obtain ⟨tail, rr, ends, nd, len, edges, adv⟩ := route_certificate (residualGraph c f) s t d h
    cases ex : leastArc (residual c f) (pathArcs s tail) with
    | none => simp [select,h,rr,ex] at eq
    | some a =>
      obtain ⟨mem, least⟩ := leastArc_sound ex
      obtain ⟨k,dk,_⟩ := adv a.1 a.2 (by simpa using mem)
      simp [select,h,rr,ex,dk] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨ends,nd,fun u v h => (residual_edge _ _ _ _).mp (edges u v h),
        adv,mem,fun u v h => least (u,v) h,dk⟩

theorem selection_exists (c f : Flow n) (s t : Fin n) (ne : s ≠ t) {d : ℕ}
    (h : distance (residualGraph c f) s t = some d) : ∃ xs e, select c f s t = some (xs,e) := by
  obtain ⟨tail, rr, ends, nd, len, edges, adv⟩ := route_certificate (residualGraph c f) s t d h
  cases tail with
  | nil => exact (ne ends).elim
  | cons b tail =>
    have ex : ∃ a, leastArc (residual c f) (pathArcs s (b::tail)) = some a := ⟨_,rfl⟩
    obtain ⟨a, ex⟩ := ex
    obtain ⟨mem,_⟩ := leastArc_sound ex
    obtain ⟨k,dk,_⟩ := adv a.1 a.2 (by simpa using mem)
    exact ⟨b::tail,(a,k),by simp [select,h,rr,ex,dk]⟩

def next (c f : Flow n) (s t : Fin n) : Option (Flow n × Event n) := do
  let (xs, event) ← select c f s t
  let d := residual c f event.1.1 event.1.2
  pure (augment c f d (pathArcs s xs),event)

theorem step_sound {c f f' : Flow n} {s t : Fin n} {e : Event n} (ne : s ≠ t)
    (feas : Feasible c f s t) (result : next c f s t = some (f',e)) :
    Feasible c f' s t ∧
    value f' s = value f s + residual c f e.1.1 e.1.2 ∧
    Transition s (residualGraph c f) (residualGraph c f') ∧
    Critical s (residualGraph c f) (residualGraph c f') e ∧ e.1 ∈ allowedArcs c := by
  cases sel : select c f s t with
  | none => simp [next,sel] at result
  | some pair =>
    obtain ⟨xs,a⟩ := pair
    simp [next,sel] at result
    obtain ⟨rfl,rfl⟩ := result
    have sc := selection_sound sel
    have arc : (a.1.1,a.1.2) ∈ pathArcs s xs := by simpa using sc.chosen
    have pos := sc.positive _ _ arc
    obtain ⟨ke,law⟩ := augment_correct ne feas sc.endAt sc.simple pos.le sc.least
    have move := residual_transition c f _ sc.simple pos.le sc.advances
    have old := (residual_edge _ _ _ _).mpr pos
    obtain ⟨k,dist,distHead⟩ := sc.advances _ _ arc
    have eq := Option.some.inj (sc.level.symm.trans dist)
    have gone : ¬ Edge (residualGraph c (augment c f (residual c f a.1.1 a.1.2) (pathArcs s xs)))
        a.1.1 a.1.2 := by
      rw [residual_edge,residual_update _ _ _ sc.simple]
      simp [orientedShift,arc,pathArcs_noReverse sc.simple arc]
    exact ⟨ke,law,move,⟨old,gone,sc.level,by simpa [eq] using distHead⟩,residual_supported feas old⟩

private theorem reach_ext (c f : Flow n) {s u v : Fin n} {d : ℕ}
    (p : Walk (residualGraph c f) s u d)
    (r : ResidualReach (fun u v => 0 < residual c f u v) u v) :
    ∃ k, Walk (residualGraph c f) s v k := by
  induction r generalizing d with
  | refl => exact ⟨d,p⟩
  | prepend edge path ih => exact ih (p.step ((residual_edge c f _ _).mpr edge))

theorem next_none_noPath {c f : Flow n} {s t : Fin n} (ne : s ≠ t)
    (stop : next c f s t = none) : ¬ ResidualReach (fun u v => 0 < residual c f u v) s t := by
  intro r
  have path := reach_ext c f (Walk.start (g := residualGraph c f) (s := s)) r
  cases h : distance (residualGraph c f) s t with
  | none => exact (distance_none_iff _ _ _).mp h path
  | some d =>
    obtain ⟨xs,e,sel⟩ := selection_exists c f s t ne h
    simp [next,sel] at stop

/-- Use at most the given number of augmentation attempts, recording one
critical residual orientation for each successful attempt. -/
def runSteps (c : Flow n) (s t : Fin n) : ℕ → Flow n → Flow n × List (Event n)
  | 0, f => (f,[])
  | k+1, f =>
    match next c f s t with
    | none => (f,[])
    | some (f',e) =>
      let (last,events) := runSteps c s t k f'
      (last,e::events)

theorem runSteps_spec (c : Flow n) (s t : Fin n) (ne : s ≠ t) (fuel : ℕ)
    {f : Flow n} (feas : Feasible c f s t) :
    let (last, events) := runSteps c s t fuel f
    Feasible c last s t ∧ Trace s (residualGraph c f) events ∧
      (∀ e ∈ events, e.1 ∈ allowedArcs c) ∧ events.length ≤ fuel ∧
      (events.length < fuel → next c last s t = none) := by
  induction fuel generalizing f with
  | zero => simp [runSteps,feas,Trace.empty]
  | succ k ih =>
    cases step : next c f s t with
    | none => simp [runSteps,step,feas,Trace.empty]
    | some p =>
      obtain ⟨f',e⟩ := p
      obtain ⟨feas',_,move,critical,arc⟩ := step_sound ne feas step
      cases run : runSteps c s t k f' with
      | mk last rest =>
        have old := ih feas'
        rw [run] at old
        obtain ⟨valid,trace,allowed,le,stop⟩ := old
        simp only [runSteps,step,run,List.length_cons]
        refine ⟨valid,.augment move critical trace,?_,by omega,fun lt => stop (by omega)⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact arc
        · exact allowed a ha

/-- Use one additional attempt to observe that the final residual sink
is unreachable. The fuel depends only on the network topology. -/
def run (c : Flow n) (s t : Fin n) : Flow n × List (Event n) :=
  runSteps c s t ((allowedArcs c).card * (n/2) + 1) (fun _ _ => 0)

theorem run_correct (c : Flow n) (s t : Fin n) (ne : s ≠ t) (nonneg : ∀ u v, 0 ≤ c u v) :
    let (f,events) := run c s t
    events.length ≤ (allowedArcs c).card * (n/2) ∧
    events.length ≤ (2 * (originalArcs c).card) * (n/2) ∧
    ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧ value f s = cutCapacity c S ∧ Maximum c f s t ∧
      ∀ T : Finset (Fin n), s ∈ T → t ∉ T → cutCapacity c S ≤ cutCapacity c T := by
  have spec := runSteps_spec c s t ne ((allowedArcs c).card * (n/2) + 1) (zero_feasible nonneg s t)
  change (let (f, events) := run c s t
      Feasible c f s t ∧ Trace s (residualGraph c fun _ _ => 0) events ∧
      (∀ e ∈ events, e.1 ∈ allowedArcs c) ∧ events.length ≤ (allowedArcs c).card * (n/2) + 1 ∧
      (events.length < (allowedArcs c).card * (n/2) + 1 → next c f s t = none)) at spec
  cases h : run c s t with
  | mk f events =>
    rw [h] at spec
    obtain ⟨valid,trace,allowed,_,stop⟩ := spec
    have bound := trace.iteration_bound _ allowed
    exact ⟨bound,bound.trans (Nat.mul_le_mul_right _ (allowedArcs_card c)),
      residual_cut valid (next_none_noPath ne (stop (by omega)))⟩

end CLRS.MaximumFlow.Edmonds
