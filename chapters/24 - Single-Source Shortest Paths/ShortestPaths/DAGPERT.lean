import ShortestPaths.DAGLongest

namespace CLRS.ShortestPaths.DAG

/-- Add a zero-time dummy event before every job. An edge entering a
job carries the receiving job's duration. -/
def pertGraph (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) : Adj (n+1) :=
  Fin.cases ((List.finRange n).map fun v => (v.succ,duration v))
    (fun u => (adj u).map fun v => (v.succ,duration v))

theorem pert_initial_arc (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) (v : Fin n) :
    (v.succ,duration v) ∈ pertGraph adj duration 0 :=
  List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩

theorem pert_job_arc (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) (u v : Fin n)
    (h : v ∈ adj u) : (v.succ,duration v) ∈ pertGraph adj duration u.succ :=
  List.mem_map.mpr ⟨v,h,rfl⟩

theorem pert_forward (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (fwd : ∀ u v, v ∈ adj u → u < v) : Forward (pertGraph adj duration) := by
  intro u
  refine Fin.cases ?_ ?_ u
  · intro v w h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    cases e
    exact Nat.zero_lt_succ _
  · intro x v w h
    obtain ⟨y,mem,e⟩ := List.mem_map.mp h
    cases e
    exact Nat.succ_lt_succ (fwd _ _ mem)

def completion (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) (v : Fin n) : ℤ :=
  (longest (pertGraph adj duration) 0 v.succ).getD 0

def Schedule (adj : Fin n → List (Fin n)) (duration finish : Fin n → ℤ) : Prop :=
  (∀ v, duration v ≤ finish v) ∧
  ∀ u v, v ∈ adj u → finish u + duration v ≤ finish v

theorem completion_chain (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (fwd : ∀ u v, v ∈ adj u → u < v) (v : Fin n) :
    Walk (pertGraph adj duration) 0 v.succ (completion adj duration v) ∧
      ∀ d, Walk (pertGraph adj duration) 0 v.succ d → d ≤ completion adj duration v := by
  have p := longest_paths (pert_forward adj duration fwd) 0 v.succ
  have direct : Walk (pertGraph adj duration) 0 v.succ (duration v) := by
    simpa using Walk.step (Walk.start (g:=pertGraph adj duration) (source:=0))
      (pert_initial_arc adj duration v)
  cases eq : longest (pertGraph adj duration) 0 v.succ with
  | none =>
    rw [eq] at p
    exact (p _ direct).elim
  | some d => simpa [completion,eq] using p

/-- The actual dynamic-programming result is a feasible PERT schedule for
all jobs and is pointwise earliest among feasible schedules. -/
theorem completion_earliest (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (fwd : ∀ u v, v ∈ adj u → u < v) :
    Schedule adj duration (completion adj duration) ∧
      ∀ t, Schedule adj duration t → ∀ v, completion adj duration v ≤ t v := by
  constructor
  · constructor
    · intro v
      have p := Walk.step (Walk.start (g:=pertGraph adj duration) (source:=0))
        (pert_initial_arc adj duration v)
      simpa using (completion_chain adj duration fwd v).2 _ p
    · intro u v edge
      exact (completion_chain adj duration fwd v).2 _ (.step
        (completion_chain adj duration fwd u).1 (pert_job_arc adj duration u v edge))
  · intro t h v
    let extended : Fin (n+1) → ℤ := Fin.cases 0 t
    have constraint : ∀ a b w, (b,w) ∈ pertGraph adj duration a →
        extended a + w ≤ extended b := by
      intro a
      refine Fin.cases ?_ ?_ a
      · intro b w e
        obtain ⟨i,_,eq⟩ := List.mem_map.mp e
        cases eq
        simpa [extended] using h.1 i
      · intro i b w e
        obtain ⟨j,edge,eq⟩ := List.mem_map.mp e
        cases eq
        exact h.2 i j edge
    simpa [extended] using critical_lower_bound extended constraint
      (completion_chain adj duration fwd v).1

/-- The all-jobs interface shares one relaxation sweep. -/
def completionTable (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ) : Vector ℤ n :=
  let table := run (negate (pertGraph adj duration)) 0
  Vector.ofFn fun v => ((table.get v.succ).map Int.neg).getD 0

@[simp] theorem completionTable_get (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (v : Fin n) : (completionTable adj duration).get v = completion adj duration v := by
  simp [completionTable,completion,longest,Vector.get]

theorem completionTable_earliest (adj : Fin n → List (Fin n)) (duration : Fin n → ℤ)
    (fwd : ∀ u v, v ∈ adj u → u < v) :
    Schedule adj duration (completionTable adj duration).get ∧
      ∀ t, Schedule adj duration t → ∀ v, (completionTable adj duration).get v ≤ t v := by
  have eq : (completionTable adj duration).get = completion adj duration := by
    funext v
    exact completionTable_get adj duration v
  rw [eq]
  exact completion_earliest adj duration fwd

end CLRS.ShortestPaths.DAG
