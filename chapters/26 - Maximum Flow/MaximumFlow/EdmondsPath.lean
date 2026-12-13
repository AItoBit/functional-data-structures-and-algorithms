import MaximumFlow.Edmonds
import MaximumFlow.AugmentPath

namespace CLRS.MaximumFlow.Edmonds

open CLRS.GraphAlgorithms.BFS

theorem pathEnd_snoc (s v : V) (xs : List V) :
    pathEnd s (xs ++ [v]) = v := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xs ih => exact ih u

theorem pathArcs_snoc (s v : V) (xs : List V) :
    pathArcs s (xs ++ [v]) = pathArcs s xs ++ [(pathEnd s xs,v)] := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xs ih =>
    simp only [List.cons_append, pathArcs, pathEnd]
    rw [ih u]

theorem path_end {n : ℕ} {g : Digraph n} {s v : Fin n} {xs : List (Fin n)}
    (p : Path g s v xs) : pathEnd s xs = v := by
  cases p with
  | start => rfl
  | step => exact pathEnd_snoc _ _ _

theorem path_arcs {n : ℕ} {g : Digraph n} {s v : Fin n} {xs : List (Fin n)}
    (p : Path g s v xs) : ∀ a b, (a,b) ∈ pathArcs s xs → Edge g a b := by
  induction p with
  | start => simp [pathArcs]
  | @step u v vs p edge ih =>
    intro a b m
    rw [pathArcs_snoc,path_end p] at m
    rcases List.mem_append.mp m with m | m
    · exact ih a b m
    · cases List.mem_singleton.mp m
      exact edge

/-- Each prefix of a shortest residual path is itself shortest. -/
theorem path_advances {n : ℕ} {g : Digraph n} {s v : Fin n} {xs : List (Fin n)}
    (p : Path g s v xs) (short : distance g s v = some xs.length) :
    ∀ a b, (a,b) ∈ pathArcs s xs →
      ∃ k, distance g s a = some k ∧ distance g s b = some (k+1) := by
  induction p with
  | start => simp [pathArcs]
  | @step u v vs p edge ih =>
    obtain ⟨k,le,dist⟩ := distance_complete g s u _ (path_walk p)
    have kEq : k = vs.length := by
      by_contra nq
      have pOld := (distance_sound g s u k dist).1.step edge
      exact (distance_sound g s v _ short).2 (k+1) (by simp; omega) pOld
    subst k
    intro a b m
    rw [pathArcs_snoc,path_end p] at m
    rcases List.mem_append.mp m with m | m
    · exact ih dist a b m
    · cases List.mem_singleton.mp m
      exact ⟨_,dist,by simpa using short⟩

private theorem path_level_lower {n : ℕ} {g : Digraph n} {s u : Fin n} {xs : List (Fin n)}
    (good : ∀ a b, (a,b) ∈ pathArcs u xs →
      ∃ k, distance g s a = some k ∧ distance g s b = some (k+1))
    {d : ℕ} (current : distance g s u = some d) :
    ∀ v ∈ xs, ∃ k, d < k ∧ distance g s v = some k := by
  induction xs generalizing u d with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨k,du,da⟩ := good u a (by simp [pathArcs])
    have dk := Option.some.inj (current.symm.trans du)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | rest
    · exact ⟨k+1,by omega,da⟩
    · obtain ⟨l,kl,eq⟩ := ih (fun x y h => good x y (List.mem_cons_of_mem _ h)) da v rest
      exact ⟨l,by omega,eq⟩

theorem advancing_simple {n : ℕ} {g : Digraph n} {s u : Fin n} {xs : List (Fin n)}
    (good : ∀ a b, (a,b) ∈ pathArcs u xs →
      ∃ k, distance g s a = some k ∧ distance g s b = some (k+1)) :
    (u :: xs).Nodup := by
  induction xs generalizing u with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨k,du,da⟩ := good u a (by simp [pathArcs])
    refine List.nodup_cons.mpr ⟨?_,ih fun x y h => good x y (List.mem_cons_of_mem _ h)⟩
    intro h
    obtain ⟨l,lt,dl⟩ := path_level_lower good du u h
    exact (Nat.ne_of_lt lt) (Option.some.inj (du.symm.trans dl))

/-- The selected BFS path carries all the combinatorial certificates
needed by augmentation and the Edmonds–Karp iteration bound. -/
theorem route_certificate {n : ℕ} (g : Digraph n) (s t : Fin n) (d : ℕ)
    (reachable : distance g s t = some d) :
    ∃ tail, route g s d t = some tail ∧ pathEnd s tail = t ∧ (s::tail).Nodup ∧
      tail.length = d ∧
      (∀ a b, (a,b) ∈ pathArcs s tail → Edge g a b) ∧
      ∀ a b, (a,b) ∈ pathArcs s tail →
        ∃ k, distance g s a = some k ∧ distance g s b = some (k+1) := by
  obtain ⟨tail, out, p, len⟩ := route_correct g s t d reachable
  have adv := path_advances p (len.symm ▸ reachable)
  exact ⟨tail, out, path_end p, advancing_simple adv, len, path_arcs p, adv⟩

end CLRS.MaximumFlow.Edmonds
