import MaximumFlow.PushRun

namespace CLRS.MaximumFlow.Push

/-- A push can remove admissible arcs. Its reverse residual arc cannot
be admissible at the unchanged heights. -/
theorem push_admissible_subset {c : Matrix n} {x : State n} {s t u v a b : Vertices n}
    (hu : active s t x u) (arc : admissible c x u v)
    (ab : admissible c (push c x u v) a b) : admissible c x a b := by
  obtain ⟨r,h⟩ := ab
  change x.height a = x.height b + 1 at h
  change 0 < residual c (pushFlow x.flow u v (amount c x u v)) a b at r
  rw [residual_push] at r
  refine ⟨?_,h⟩
  have pos : 0 < amount c x u v := lt_min hu.2.2 arc.1
  by_cases back : a = v ∧ b = u
  · obtain ⟨rfl,rfl⟩ := back
    have := arc.2
    omega
  · simp only [if_neg back, add_zero] at r
    by_cases fwd : a = u ∧ b = v
    · simp only [if_pos fwd] at r
      omega
    · simpa only [if_neg fwd,sub_zero] using r

/-- Increasing a valid height while preserving residual capacities
cannot create an admissible incoming arc. -/
theorem no_admissible_into_raised {c : Matrix n} {x : State n} {s t u a : Vertices n}
    {top : ℕ} (ok : Valid c s t x) (hi : x.height u < top) :
    ¬ admissible c (setHeight x u top) a u := by
  intro arc
  have ne := admissible_ne arc
  have r : 0 < residual c x.flow a u := arc.1
  have old := ok.2.2.2 a u r
  have new := arc.2
  simp [setHeight, ne] at new
  omega

theorem admissible_path_height {c : Matrix n} {x : State n}
    (a : Vertices n) (xs : List (Vertices n))
    (ok : ∀ u v, (u,v) ∈ pathArcs a xs → admissible c x u v) :
    x.height a = x.height (pathEnd a xs) + xs.length := by
  induction xs generalizing a with
  | nil => simp [pathEnd]
  | cons b xs ih =>
    have first := (ok a b (by simp [pathArcs])).2
    have tail := ih b (fun u v h => ok u v (by simp [pathArcs,h]))
    simp only [pathEnd,List.length_cons]
    omega

/-- The admissible digraph has no nonempty closed walk. -/
theorem admissible_no_cycle {c : Matrix n} {x : State n} {a : Vertices n}
    {xs : List (Vertices n)}
    (ok : ∀ u v, (u,v) ∈ pathArcs a xs → admissible c x u v)
    (closed : pathEnd a xs = a) : xs = [] := by
  have h := admissible_path_height a xs ok
  rw [closed] at h
  exact List.length_eq_zero_iff.mp (by omega)

end CLRS.MaximumFlow.Push
