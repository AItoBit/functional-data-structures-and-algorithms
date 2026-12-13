import GraphAlgorithms.BFSPaths
import GraphAlgorithms.BFSIndexed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CLRS.MaximumFlow.Edmonds

open CLRS.GraphAlgorithms.BFS
open scoped BigOperators

abbrev Digraph (n : ℕ) := Adj n
abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev Event (n : ℕ) := Arc n × ℕ

/-- All fresh residual arcs reverse an arc of the previously selected
shortest path. The path property needed below is that old BFS distance
increases by exactly one on each arc of the selected path. -/
def Transition (s : Fin n) (g h : Digraph n) : Prop :=
  ∀ u v, Edge h u v → ¬ Edge g u v →
    ∃ k, distance g s v = some k ∧ distance g s u = some (k+1)

theorem distance_lt (g : Digraph n) (s v : Fin n) (d : ℕ)
    (eq : distance g s v = some d) : d < n := by
  obtain ⟨_,idx,_⟩ := locate_sound v _ d eq
  have b := (List.getElem?_eq_some_iff.mp idx).choose
  simpa [frontiers] using b

theorem distance_source (g : Digraph n) (s : Fin n) : distance g s s = some 0 :=
  (distance_iff g s s 0).mpr ⟨.start, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem edge_bound {g : Digraph n} {s u v : Fin n} {d : ℕ}
    (hu : distance g s u = some d) (edge : Edge g u v) :
    ∃ a ≤ d+1, distance g s v = some a :=
  distance_complete g s v _ ((distance_sound g s u _ hu).1.step edge)

/-- Lemma 26.8, strengthening monotonicity to include unreachable vertices:
a finite new distance implies that the old distance was already finite. -/
theorem transition_walk {s : Fin n} {g h : Digraph n} (move : Transition s g h)
    {v : Fin n} {i : ℕ} (p : Walk h s v i) : ∃ k ≤ i, distance g s v = some k := by
  induction p with
  | start => exact ⟨0, le_rfl, distance_source g s⟩
  | @step u v i p e ih =>
    obtain ⟨d, di, eOld⟩ := ih
    by_cases pers : Edge g u v
    · obtain ⟨a, ha, e⟩ := edge_bound eOld pers
      exact ⟨a, by omega, e⟩
    · obtain ⟨k, hv, hu⟩ := move u v e pers
      rw [eOld, Option.some.injEq] at hu
      exact ⟨k, by omega, hv⟩

theorem transition_distance {s : Fin n} {g h : Digraph n} (move : Transition s g h)
    {v : Fin n} {i : ℕ} (e : distance h s v = some i) :
    ∃ k ≤ i, distance g s v = some k :=
  transition_walk move (distance_sound h s v i e).1

theorem transition_none {s : Fin n} {g h : Digraph n} (move : Transition s g h)
    {v : Fin n} (unreachable : distance g s v = none) : distance h s v = none := by
  cases e : distance h s v with
  | none => rfl
  | some d =>
    obtain ⟨_, _, eq⟩ := transition_distance move e
    simp [unreachable] at eq

inductive Evolution (s : Fin n) : Digraph n → Digraph n → Prop
  | here (g) : Evolution s g g
  | step {g h z} : Transition s g h → Evolution s h z → Evolution s g z

theorem Evolution.distance_le {s : Fin n} {g h : Digraph n}
    (trace : Evolution s g h) {v : Fin n} {j : ℕ} (eq : distance h s v = some j) :
    ∃ i ≤ j, distance g s v = some i := by
  induction trace with
  | here => exact ⟨j, le_rfl, eq⟩
  | step move rest ih =>
    obtain ⟨k, kj, h⟩ := ih eq
    obtain ⟨i, ik, g⟩ := transition_distance move h
    exact ⟨i, ik.trans kj, g⟩

/-- When a missing arc returns, an augmentation used the opposite arc;
the reverse orientation gives one additional unit at its source. -/
theorem Evolution.returned {s u v : Fin n} {g z : Digraph n}
    (trace : Evolution s g z) (absent : ¬ Edge g u v) (present : Edge z u v)
    {a b : ℕ} (start : distance g s v = some a) (finish : distance z s u = some b) :
    a + 1 ≤ b := by
  induction trace generalizing a with
  | here => exact (absent present).elim
  | @step g h z move tail ih =>
    by_cases appear : Edge h u v
    · obtain ⟨k, eqV, eqU⟩ := move u v appear absent
      have ak : a = k := Option.some.inj (start.symm.trans eqV)
      obtain ⟨m, mb, eqM⟩ := (Evolution.step move tail).distance_le finish
      have mk := Option.some.inj (eqM.symm.trans eqU)
      omega
    · obtain ⟨d, _, dd⟩ := edge_bound finish present
      obtain ⟨c, _, eqC⟩ := tail.distance_le dd
      obtain ⟨a', le, eqA⟩ := transition_distance move eqC
      have e : a = a' := Option.some.inj (start.symm.trans eqA)
      have higher := ih appear present eqC finish
      omega

/-- A charged event records an arc that vanishes on an augmentation. Its
level is the old distance of its tail. -/
structure Critical {n : ℕ} (s : Fin n) (g h : Digraph n) (e : Event n) : Prop where
  old : Edge g e.1.1 e.1.2
  gone : ¬ Edge h e.1.1 e.1.2
  tailDist : distance g s e.1.1 = some e.2
  headDist : distance g s e.1.2 = some (e.2+1)

inductive Trace (s : Fin n) : Digraph n → List (Event n) → Prop
  | empty (g) : Trace s g []
  | augment {g h events e} : Transition s g h → Critical s g h e →
      Trace s h events → Trace s g (e :: events)

theorem Trace.before_event {s : Fin n} {g : Digraph n} {events : List (Event n)}
    (trace : Trace s g events) {e : Event n} (he : e ∈ events) :
    ∃ h z, Evolution s g h ∧ Critical s h z e := by
  induction trace with
  | empty => simp at he
  | @augment g h events f move crit rest ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨g, h, .here _, crit⟩
    · obtain ⟨a, b, sub, ec⟩ := ih he
      exact ⟨a, b, .step move sub, ec⟩

/-- An oriented arc can be charged again only after its tail distance
has advanced by at least two. -/
theorem Trace.separated {s : Fin n} {g : Digraph n} {events : List (Event n)}
    (trace : Trace s g events) :
    events.Pairwise (fun a b => a.1 = b.1 → a.2 + 2 ≤ b.2) := by
  induction trace with
  | empty => exact .nil
  | @augment g h events f move crit rest ih =>
    refine .cons (fun e he same => ?_) ih
    obtain ⟨start, finish, sub, event⟩ := rest.before_event he
    have old := event.old
    have tFinal := event.tailDist
    have hd := event.headDist
    rw [← same] at old tFinal hd
    obtain ⟨d, _, dv⟩ := sub.distance_le hd
    obtain ⟨k, kd, kv⟩ := transition_distance move dv
    have eq := Option.some.inj (crit.headDist.symm.trans kv)
    have inc := sub.returned crit.gone old dv tFinal
    omega

theorem Trace.level_bound {s : Fin n} {g : Digraph n} {events : List (Event n)}
    (trace : Trace s g events) (e : Event n) (he : e ∈ events) : e.2 + 2 ≤ n := by
  obtain ⟨h,_,_,cert⟩ := trace.before_event he
  exact Nat.succ_le_of_lt (distance_lt h s e.1.2 _ cert.headDist)

theorem countLevels {xs : List ℕ}
    (sep : xs.Pairwise (fun a b => a+2 ≤ b)) (low : ∀ a ∈ xs, l ≤ a)
    (hi : ∀ a ∈ xs, a+2 ≤ n) (bound : l ≤ n) :
    l+2*xs.length ≤ n := by
  induction xs generalizing l with
  | nil => simpa
  | cons a xs ih =>
    have al := low a (by simp)
    have ah := hi a (by simp)
    have members := (List.pairwise_cons.mp sep).1
    have tail := ih (List.pairwise_cons.mp sep).2 members (fun x hx => hi x (by simp [hx])) ah
    simp only [List.length_cons]
    omega

theorem Trace.per_arc_bound {s : Fin n} {g : Digraph n} {events : List (Event n)}
    (trace : Trace s g events) (arc : Arc n) :
    (events.filter (fun e => e.1 = arc)).length ≤ n/2 := by
  let es := events.filter fun e => e.1 = arc
  have pairs := trace.separated.sublist (List.filter_sublist (p := fun e => decide (e.1 = arc)))
  have separated : es.Pairwise (fun a b => a.2 + 2 ≤ b.2) := pairs.imp_of_mem
    (fun {a b} ha hb rel => rel
      ((of_decide_eq_true (List.mem_filter.mp ha).2 : a.1 = arc).trans
        ((of_decide_eq_true (List.mem_filter.mp hb).2 : b.1 = arc).symm)))
  have p : (es.map Prod.snd).Pairwise (fun a b => a+2 ≤ b) := List.pairwise_map.mpr separated
  have hi (x : ℕ) (hm : x ∈ es.map Prod.snd) : x+2 ≤ n := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact trace.level_bound e (List.mem_of_mem_filter he)
  have size := countLevels (xs := es.map Prod.snd) p (fun x _ => Nat.zero_le _) hi (Nat.zero_le _)
  simp only [List.length_map,Nat.zero_add] at size
  change es.length ≤ n/2
  omega

private theorem sum_fibers {α β : Type} [DecidableEq α] (f : β → α) (allowed : Finset α)
    (events : List β) (member : ∀ e ∈ events, f e ∈ allowed) :
    ∑ a ∈ allowed, (events.filter fun e => f e = a).length = events.length := by
  classical
  induction events with
  | nil => simp
  | cons b es ih =>
    have bAllowed := member b (by simp)
    have eq (a : α) : ((b::es).filter fun e => f e = a).length =
        (if a = f b then 1 else 0) + (es.filter fun e => f e = a).length := by
      by_cases h : a = f b <;> simp [h,eq_comm,Nat.add_comm]
    have single : (∑ a ∈ allowed, if a = f b then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem (f b) bAllowed]
      · simp
      · intro a _ ne
        simp [ne]
    simp only [eq,Finset.sum_add_distrib,single,
      List.length_cons,ih (fun e he => member e (by simp [he])),Nat.add_comm]

/-- At most floor(|V|/2) charges per oriented arc, hence at most
floor(|V|/2) times the number of possible residual orientations. -/
theorem Trace.iteration_bound {s : Fin n} {g : Digraph n} {events : List (Event n)}
    (trace : Trace s g events) (allowed : Finset (Arc n))
    (member : ∀ e ∈ events, e.1 ∈ allowed) :
    events.length ≤ allowed.card * (n/2) := by
  rw [← sum_fibers Prod.fst allowed events member]
  calc
    _ ≤ ∑ _ ∈ allowed, n/2 := Finset.sum_le_sum (fun a _ => trace.per_arc_bound a)
    _ = _ := by simp [Nat.mul_comm]

/-- Arc-indexed work model with one BFS and linear augmentation per step. -/
theorem Trace.work_bound {s : Fin n} {g : Digraph n} {events : List (Event n)}
    (trace : Trace s g events) (allowed : Finset (Arc n))
    (member : ∀ e ∈ events, e.1 ∈ allowed) (work perIteration : ℕ)
    (budget : work ≤ events.length * perIteration) :
    work ≤ allowed.card * (n/2) * perIteration :=
  budget.trans (Nat.mul_le_mul_right _ (trace.iteration_bound allowed member))

end CLRS.MaximumFlow.Edmonds
