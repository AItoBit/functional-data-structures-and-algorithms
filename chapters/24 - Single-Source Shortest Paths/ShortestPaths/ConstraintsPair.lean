import ShortestPaths.ConstraintsBellman

namespace CLRS.ShortestPaths.Constraints

def finiteArc (c : Constraint (Fin n)) : Bellman.Arc n := ⟨c.src,c.dst,c.bound⟩

theorem finite_walk_inequality {cs : List (Constraint (Fin n))} {s t : Fin n} {c : ℤ} {k : ℕ}
    (walk : Bellman.Walk (cs.map finiteArc) s t c k) (p : Fin n → ℤ) (ok : Feasible cs p) :
    p t ≤ p s+c :=
  walk_inequality walk p (by
    intro a ha
    obtain ⟨edge,hit,rfl⟩ := List.mem_map.mp ha
    exact ok edge hit)

theorem finite_success {cs : List (Constraint (Fin n))} (x : Fin n → ℤ)
    (ok : Feasible cs x) (s : Fin n) : (Bellman.run (cs.map finiteArc) s).2 = true := by
  apply (Bellman.success_iff _ _).mpr
  intro v _ w k closed
  have := finite_walk_inequality closed x ok
  omega

theorem foldMax_initial (xs : List ℤ) (a : ℤ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons l ls ih => exact (le_max_left a l).trans (ih _)

theorem foldMax_mem (xs : List ℤ) (a i : ℤ) (h : i ∈ xs) :
    i ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact (le_max_right a i).trans (foldMax_initial xs _)
    · exact ih _ ht

theorem completion_feasible {cs : List (Constraint (Fin n))} (x : Fin n → ℤ)
    (ok : Feasible cs x) {d : Bellman.Labels n} (stable : Bellman.Stable (cs.map finiteArc) d)
    (shift : ℤ)
    (enough : ∀ c ∈ cs, (d c.dst).getD 0-(x c.src+c.bound) ≤ shift) :
    Feasible cs (fun v => (d v).getD (x v+shift)) := by
  intro e he
  have used := ok e he
  have hit : finiteArc e ∈ cs.map finiteArc := List.mem_map.mpr ⟨e,he,rfl⟩
  have property := stable (finiteArc e) hit
  change (∀ c, Bellman.Upper (d e.src) c → Bellman.Upper (d e.dst) (c+e.bound)) at property
  cases s : d e.src with
  | some a =>
    have ub := property a ((Bellman.upper_some a a).mpr le_rfl |> (s.symm ▸ ·))
    obtain ⟨b,t,le⟩ := ub
    simpa [s,t] using le
  | none =>
    have k := enough e he
    cases t : d e.dst with
    | none => simp [s,t]; omega
    | some b => simp [s,t] at *; omega

/-- Linear-programming optimum for a reachable pair. The Bellman–Ford
distance attains the largest potential gap among feasible solutions. -/
theorem reachable_pair_optimum {cs : List (Constraint (Fin n))}
    (x : Fin n → ℤ) (ok : Feasible cs x) (s t : Fin n)
    (a : ℤ) (exactLabel : (Bellman.run (cs.map finiteArc) s).1 t = some a) :
    ∃ p, Feasible cs p ∧ p t-p s = a ∧ ∀ q, Feasible cs q → q t-q s ≤ a := by
  let d := (Bellman.run (cs.map finiteArc) s).1
  have yes := finite_success x ok s
  have st : Bellman.Stable (cs.map finiteArc) d := Bellman.check_stable _ _ yes
  have up : Bellman.Upper (d s) 0 := Bellman.source_upper _ _ _
  obtain ⟨b,hb,le⟩ := up
  obtain ⟨⟨k₁,w₁⟩,_⟩ := (Bellman.success_exact (cs.map finiteArc) s s yes).1 b hb
  have zero : b = 0 := by
    have := finite_walk_inequality w₁ x ok
    omega
  let shift := (cs.map fun c => (d c.dst).getD 0 - (x c.src+c.bound)).foldl max 0
  have enough (c) (hc : c ∈ cs) : (d c.dst).getD 0 - (x c.src+c.bound) ≤ shift := by
    exact foldMax_mem _ 0 _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  let p (v) := (d v).getD (x v+shift)
  have hp : Feasible cs p := completion_feasible x ok st shift enough
  obtain ⟨⟨k,w⟩,_⟩ := (Bellman.success_exact (cs.map finiteArc) s t yes).1 a exactLabel
  have pa : p t = a := by simp [p,d,exactLabel]
  have pz : p s = 0 := by simp [p,hb,zero]
  refine ⟨p,hp,by omega,?_⟩
  intro q hq
  have := finite_walk_inequality w q hq
  omega

/-- If the target is unreachable and the constraint system is feasible,
the same LP objective is unbounded above. -/
theorem unreachable_pair_unbounded {cs : List (Constraint (Fin n))}
    (x : Fin n → ℤ) (ok : Feasible cs x) (s t : Fin n)
    (noneTarget : (Bellman.run (cs.map finiteArc) s).1 t = none) (M : ℤ) :
    ∃ p, Feasible cs p ∧ M ≤ p t-p s := by
  let d := (Bellman.run (cs.map finiteArc) s).1
  have yes := finite_success x ok s
  have st : Bellman.Stable (cs.map finiteArc) d := Bellman.check_stable _ _ yes
  have up : Bellman.Upper (d s) 0 := Bellman.source_upper _ _ _
  obtain ⟨b,hb,le⟩ := up
  let shift := (cs.map fun c => (d c.dst).getD 0 - (x c.src+c.bound)).foldl max (M+b-x t)
  have enough (c) (hc : c ∈ cs) : (d c.dst).getD 0 - (x c.src+c.bound) ≤ shift := by
    exact foldMax_mem _ _ _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have low : M+b-x t ≤ shift := foldMax_initial _ _
  let p (v) := (d v).getD (x v+shift)
  have hp : Feasible cs p := completion_feasible x ok st shift enough
  have ps : p s = b := by simp [p,hb]
  have pt : p t = x t+shift := by simp [p,d,noneTarget]
  exact ⟨p,hp,by omega⟩

end CLRS.ShortestPaths.Constraints
