import ShortestPaths.Constraints
import ShortestPaths.BellmanCycles
import Mathlib.Data.List.FinRange

namespace CLRS.ShortestPaths.Constraints

open Bellman

def zeroArc (v : Fin n) : Bellman.Arc (n+1) := ⟨0,v.succ,0⟩
def constraintArc (c : Constraint (Fin n)) : Bellman.Arc (n+1) := ⟨c.src.succ,c.dst.succ,c.bound⟩

def graph (cs : List (Constraint (Fin n))) : List (Bellman.Arc (n+1)) :=
  (List.finRange n).map zeroArc ++ cs.map constraintArc

theorem zero_mem (cs : List (Constraint (Fin n))) (v : Fin n) :
    zeroArc v ∈ graph cs := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩

theorem original_mem (cs : List (Constraint (Fin n))) (c : Constraint (Fin n)) (h : c ∈ cs) :
    constraintArc c ∈ graph cs := List.mem_append_right _ (List.mem_map.mpr ⟨c,h,rfl⟩)

theorem walk_inequality {es : List (Bellman.Arc n)} {s t : Fin n} {c : ℤ} {k : ℕ}
    (walk : Bellman.Walk es s t c k) (p : Fin n → ℤ)
    (bounds : ∀ a ∈ es, p a.dst ≤ p a.src+a.weight) :
    p t ≤ p s+c := by
  induction walk with
  | zero => omega
  | step h _ ih => have := bounds _ h; omega

theorem figure_bellman_success_iff (cs : List (Constraint (Fin n))) :
    (Bellman.run (graph cs) 0).2 = true ↔ ∃ x, Feasible cs x := by
  constructor
  · intro h
    let d := (Bellman.run (graph cs) 0).1
    have reach (v : Fin n) : Bellman.Walk (graph cs) 0 v.succ 0 1 := by
      have step := Bellman.Walk.step (zero_mem cs v) (Bellman.Walk.zero (es := graph cs) (s := 0))
      simpa [zeroArc] using step
    have value (v : Fin n) : d v.succ = some ((d v.succ).getD 0) := by
      cases hd : d v.succ with
      | none =>
        have nf := (Bellman.success_exact (graph cs) 0 v.succ h).2.mp hd
        exact (nf ⟨0,1,reach v⟩).elim
      | some a => rfl
    refine ⟨fun v => (d v.succ).getD 0,?_⟩
    intro e em
    have stable : Bellman.Stable (graph cs) d := Bellman.check_stable _ _ h
    have edge := stable (constraintArc e) (original_mem cs e em) ((d e.src.succ).getD 0)
    change Bellman.Upper (d e.src.succ) _ → Bellman.Upper (d e.dst.succ) _ at edge
    rw [value e.src,value e.dst] at edge
    simpa [constraintArc] using edge
  · rintro ⟨x,h⟩
    let d := labels cs (Fintype.card (Fin n))
    have normalized : Feasible cs d :=
      labels_feasible_of_nonnegative _ (feasible_closed_walk h)
    let p : Fin (n+1) → ℤ := Fin.cases 0 d
    have bounds : ∀ a ∈ graph cs, p a.dst ≤ p a.src+a.weight := by
      intro a ha
      rcases List.mem_append.mp ha with hz | ho
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
        simpa [p,zeroArc,d] using labels_le_zero cs (Fintype.card (Fin n)) v
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ho
        simpa [p,constraintArc] using normalized c hc
    apply (Bellman.success_iff _ _).mpr
    intro v _ w k closed
    have := walk_inequality closed p bounds
    omega


theorem classic_labels_eq (cs : List (Constraint (Fin n))) (h : ∃ x, Feasible cs x) (v : Fin n) :
    (Bellman.run (graph cs) 0).1 v.succ = some (labels cs n v) := by
  have yes := (figure_bellman_success_iff cs).2 h
  let d := (Bellman.run (graph cs) 0).1
  have zeroPath (v : Fin n) : Bellman.Walk (graph cs) 0 v.succ 0 1 := by
    have step := Bellman.Walk.step (zero_mem cs v) (Bellman.Walk.zero (es := graph cs) (s := 0))
    simpa [zeroArc] using step
  have value (v : Fin n) : d v.succ = some ((d v.succ).getD 0) := by
    cases hv : d v.succ with
    | none =>
      exact ((Bellman.success_exact (graph cs) 0 v.succ yes).2.mp hv ⟨0,1,zeroPath v⟩).elim
    | some a => rfl
  let x (v : Fin n) := (d v.succ).getD 0
  have xval (v : Fin n) : d v.succ = some (x v) := value v
  have nonpos (v : Fin n) : x v ≤ 0 :=
    ((Bellman.success_exact (graph cs) 0 v.succ yes).1 (x v) (xval v)).2 0 1 (zeroPath v)
  have st : Bellman.Stable (graph cs) d := Bellman.check_stable _ _ yes
  have feasibleX : Feasible cs x := by
    intro e em
    have edge := st (constraintArc e) (original_mem cs e em) (x e.src)
    change Bellman.Upper (d e.src.succ) _ → Bellman.Upper (d e.dst.succ) _ at edge
    rw [xval,xval] at edge
    simpa [constraintArc] using edge
  have lo : x v ≤ labels cs n v := by
    simpa using labels_greatest cs (Fintype.card (Fin n)) x feasibleX nonpos v
  obtain ⟨y,hy⟩ := h
  let ideal := labels cs n
  let p : Fin (n+1) → ℤ := Fin.cases 0 ideal
  have idealFeasible : Feasible cs ideal := by
    simpa [ideal] using labels_feasible_of_nonnegative cs (feasible_closed_walk hy)
  have bounds : ∀ a ∈ graph cs, p a.dst ≤ p a.src+a.weight := by
    intro a ha
    rcases List.mem_append.mp ha with hz | ho
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      simpa [p,zeroArc,ideal] using labels_le_zero cs n v
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ho
      simpa [p,constraintArc] using idealFeasible c hc
  obtain ⟨k,w⟩ := ((Bellman.success_exact (graph cs) 0 v.succ yes).1 (x v) (xval v)).1
  have hi : ideal v ≤ x v := by simpa [p] using walk_inequality w p bounds
  change d v.succ = some (ideal v)
  rw [xval,le_antisymm lo hi]

/-- Initializing every variable to zero and scanning only the original
constraint edges computes the same labels as the explicit super-source. -/
theorem classic_labels_same_solver (cs : List (Constraint (Fin n))) (h : ∃ x, Feasible cs x) (v : Fin n) :
    (Bellman.run (graph cs) 0).1 v.succ = some (labels cs (Fintype.card (Fin n)) v) := by
  simpa using classic_labels_eq cs h v

end CLRS.ShortestPaths.Constraints
