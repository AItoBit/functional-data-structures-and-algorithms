import ShortestPaths.Dijkstra
import Mathlib.Data.Fin.VecNotation

namespace CLRS.ShortestPaths.Dijkstra

/-- If at most one vertex remains, its current estimate is already final. -/
theorem singleton_queue_correct {g : Adj n} {s : Fin n} {d : Distance n}
    (weights : Nonnegative g) (q : List (Fin n)) (inv : Invariant g s q d)
    (len : q.length ≤ 1) : ∀ v, Lower g s d v := by
  intro v c path
  by_cases vq : v ∈ q
  · have eq : ∀ w ∈ q, d v ≤ d w := by
      cases q with
      | nil => simp at vq
      | cons a rest =>
        have empty : rest = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at len
          omega
        subst rest
        obtain rfl := List.mem_singleton.mp vq
        intro w hw
        obtain rfl := List.mem_singleton.mp hw
        exact le_rfl
    exact frontier inv (fun x _ => weights x) eq path vq
  · exact inv.settled v vq c path

theorem run_except_last_correct {g : Adj n} {s : Fin n} (weights : Nonnegative g)
    (k : ℕ) (q : List (Fin n)) (d : Distance n) (inv : Invariant g s q d)
    (len : q.length ≤ k+1) :
    Sound g s (run g k q d) ∧ ∀ v, Lower g s (run g k q d) v := by
  induction k generalizing q d with
  | zero => exact ⟨inv.sound,singleton_queue_correct weights q inv len⟩
  | succ k ih =>
    cases e : pop d q with
    | none =>
      have q0 := (pop_none d q).mp e
      simp only [run,e]
      exact ⟨inv.sound,fun v => inv.settled v (by simp [q0])⟩
    | some p =>
      obtain ⟨u,rest⟩ := p
      have hp := (pop_spec d q u rest e).1.length_eq
      simp only [List.length_cons] at hp
      simpa only [run,e] using ih rest _ (invariant_step inv (fun x _ => weights x) e) (by omega)

theorem one_less_iteration (g : Adj n) (s : Fin n) (weights : Nonnegative g) :
    let d := run g (n-1) (List.finRange n) (initDist s)
    Sound g s d ∧ ∀ v, Lower g s d v :=
  run_except_last_correct weights (n-1) _ _ (initial_invariant g s) (by simp; omega)

/-- The only edges allowed to be negative leave the source. It is
sufficient to assume every closed walk from the source has nonnegative cost. -/
theorem source_negative_only (g : Adj n) (s : Fin n)
    (weights : ∀ x, x ≠ s → ∀ v w, (v,w) ∈ g x → 0 ≤ w)
    (cycles : ∀ w, Walk g s s w → 0 ≤ w) :
    Sound g s (dijkstra g s) ∧ ∀ v, Lower g s (dijkstra g s) v := by
  have sm : s ∈ List.finRange n := List.mem_finRange s
  cases n with
  | zero => exact Fin.elim0 s
  | succ n =>
    cases e : pop (initDist s) (List.finRange (n+1)) with
    | none =>
      have p := (pop_none _ _).mp e
      simp [p] at sm
    | some p =>
      obtain ⟨u,rest⟩ := p
      obtain ⟨perm,least⟩ := pop_spec _ _ _ _ e
      have eq : u = s := by
        by_contra ne
        have hmin := least s sm
        simp [initDist,ne] at hmin
      subst u
      have nr : s ∉ rest := by
        have nd := perm.nodup_iff.mp (List.nodup_finRange _)
        exact (List.nodup_cons.mp nd).1
      have slen := perm.length_eq
      simp only [List.length_finRange,List.length_cons] at slen
      have first := invariant_update (initial_invariant g s) e (fun c h => by
        have b := cycles c h
        change initDist s s ≤ (c : WithTop ℤ)
        simpa [initDist] using (show (0 : WithTop ℤ) ≤ (c : WithTop ℤ) by exact_mod_cast b))
      simpa only [dijkstra,run,e] using run_correct_local n rest _ first (by omega)
        (fun x hx y w hy => weights x (fun r => nr (r ▸ hx)) y w hy)

/-- A negative cross-edge improves an already processed vertex,
but its outgoing arc is not processed again. -/
def negativeExample : Adj 4 :=
  ![[(1,2),(2,5)], [(3,2)], [(1,-10)], []]

theorem negativeExample_walk : Walk negativeExample 0 3 (-3) := by
  have a : Walk negativeExample 0 2 5 := .step .start (by decide : (2,5) ∈ negativeExample 0)
  have b : Walk negativeExample 0 1 (-5) := .step a (by decide : (1,-10) ∈ negativeExample 2)
  exact .step b (by decide : (3,2) ∈ negativeExample 1)

theorem negativeExample_result : dijkstra negativeExample 0 3 = ((4 : ℤ) : WithTop ℤ) := by decide

theorem negativeExample_failure : ¬ Lower negativeExample 0 (dijkstra negativeExample 0) 3 := by
  intro h
  have b := h _ negativeExample_walk
  rw [negativeExample_result] at b
  exact (by decide : ¬ (((4 : ℤ) : WithTop ℤ) ≤ ((-3 : ℤ) : WithTop ℤ))) b

def orderOf (g : Adj n) : ℕ → List (Fin n) → Distance n → List (Fin n)
  | 0, _, _ => []
  | k+1, q, d =>
    match pop d q with
    | none => []
    | some (u,rest) => u :: orderOf g k rest (relaxRow g d u)

/-- One shortest path is 0→2→1→3, but vertex 1 is tied with 2
and is extracted before 2. -/
def tieExample : Adj 4 :=
  ![[(1,1),(2,1)], [(3,1)], [(1,0)], []]

theorem tieExample_schedule :
    orderOf tieExample 4 (List.finRange 4) (initDist 0) = [0,1,2,3] := by decide

theorem tieExample_shortest :
    Walk tieExample 0 3 2 ∧ dijkstra tieExample 0 3 = ((2 : ℤ) : WithTop ℤ) := by
  have a : Walk tieExample 0 2 1 := .step .start (by decide : (2,1) ∈ tieExample 0)
  have b : Walk tieExample 0 1 1 := .step a (by decide : (1,0) ∈ tieExample 2)
  exact ⟨.step b (by decide : (3,1) ∈ tieExample 1),by decide⟩

end CLRS.ShortestPaths.Dijkstra
