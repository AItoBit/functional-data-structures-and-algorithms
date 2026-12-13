import MaximumFlow.PushRun

namespace CLRS.MaximumFlow.Push

/-- Process one vertex until its excess vanishes or fuel is exhausted.
Each iteration searches the residual neighbors in vertex order. -/
def discharge (c : Matrix n) (s t u : Vertices n) : ℕ → State n → Option (State n)
  | 0, x => if active s t x u then none else some x
  | fuel+1, x =>
    if active s t x u then discharge c s t u fuel (next c x u) else some x

theorem discharge_spec {c : Matrix n} {s t u : Vertices n} {fuel : ℕ} {x y : State n}
    (ok : Valid c s t x) (h : discharge c s t u fuel x = some y) :
    Valid c s t y ∧ ¬ active s t y u := by
  induction fuel generalizing x y with
  | zero =>
    simp only [discharge] at h
    split at h
    · contradiction
    · rename_i no
      cases h
      exact ⟨ok,no⟩
  | succ fuel ih =>
    simp only [discharge] at h
    split at h
    · rename_i yes
      exact ih (next_valid ok yes) h
    · rename_i no
      cases h
      exact ⟨ok,no⟩

/-- The scan position divides the list into a visited prefix and a suffix.
After a relabel, the discharged vertex is moved to the front and scanning
resumes at its new successor. The final scan verifies that no vertex is active. -/
def front (c : Matrix n) (s t : Vertices n) (dischargeFuel : ℕ) :
    ℕ → List (Vertices n) → List (Vertices n) → State n → Option (State n)
  | _, _, [], x => if (step c s t x).isNone then some x else none
  | 0, _, _::_, _ => none
  | fuel+1, before, u::after, x =>
    match discharge c s t u dischargeFuel x with
    | none => none
    | some y =>
      if x.height u < y.height u
      then front c s t dischargeFuel fuel [u] (before++after) y
      else front c s t dischargeFuel fuel (before++[u]) after y

theorem front_correct {c : Matrix n} {s t : Vertices n} {fuel dischargeFuel : ℕ}
    {before after : List (Vertices n)} {x y : State n}
    (ok : Valid c s t x) (h : front c s t dischargeFuel fuel before after x = some y) :
    Maximum c y.flow s t := by
  induction fuel generalizing before after x y with
  | zero =>
    cases after with
    | nil =>
      simp only [front] at h
      split at h
      · rename_i no
        cases h
        exact inactive_maximum ok (step_none (Option.isNone_iff_eq_none.mp no))
      · contradiction
    | cons u after => simp [front] at h
  | succ fuel ih =>
    cases after with
    | nil =>
      simp only [front] at h
      split at h
      · rename_i no
        cases h
        exact inactive_maximum ok (step_none (Option.isNone_iff_eq_none.mp no))
      · contradiction
    | cons u after =>
      simp only [front] at h
      split at h
      · contradiction
      · rename_i z eq
        have valid := (discharge_spec ok eq).1
        split at h <;> exact ih valid h

def relabelToFront (c : Matrix n) (s t : Vertices n) (fuel dischargeFuel : ℕ) :
    Option (State n) :=
  front c s t dischargeFuel fuel [] ((List.finRange n).filter (fun u => u ≠ s ∧ u ≠ t))
    (initial c s)

theorem relabelToFront_correct {c : Matrix n} {s t : Vertices n} {fuel dischargeFuel : ℕ}
    {y : State n} (ne : s ≠ t) (cap : ∀ u v, 0 ≤ c u v)
    (h : relabelToFront c s t fuel dischargeFuel = some y) :
    Maximum c y.flow s t :=
  front_correct (initial_valid c s t ne cap) h

end CLRS.MaximumFlow.Push
