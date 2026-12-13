import MaximumFlow.RelabelFront

namespace CLRS.MaximumFlow.Push

abbrev Cursors (n : ℕ) := Vertices n → List (Vertices n)

/-- Discharge with a persistent cursor. A push retains the current
neighbor. An unsuccessful admissibility test advances to the next neighbor.
A scan that reaches the end checks the full list and restarts it. -/
def scanDischarge (c : Matrix n) (s t u : Vertices n) :
    ℕ → State n → List (Vertices n) → Option (State n × List (Vertices n))
  | 0, x, remaining => if active s t x u then none else some (x,remaining)
  | fuel+1, x, remaining =>
    if active s t x u then
      match remaining with
      | [] => scanDischarge c s t u fuel (next c x u) (List.finRange n)
      | v::tail =>
        if admissible c x u v
        then scanDischarge c s t u fuel (push c x u v) remaining
        else scanDischarge c s t u fuel x tail
    else some (x,remaining)

theorem scanDischarge_spec {c : Matrix n} {s t u : Vertices n} {fuel : ℕ}
    {x y : State n} {remaining cursor : List (Vertices n)}
    (ok : Valid c s t x) (h : scanDischarge c s t u fuel x remaining = some (y,cursor)) :
    Valid c s t y ∧ ¬ active s t y u := by
  induction fuel generalizing x remaining with
  | zero =>
    simp only [scanDischarge] at h
    split at h
    · contradiction
    · rename_i no
      cases h
      exact ⟨ok,no⟩
  | succ fuel ih =>
    simp only [scanDischarge] at h
    split at h
    · rename_i yes
      cases remaining with
      | nil =>
        exact ih (next_valid ok yes) h
      | cons v tail =>
        by_cases arc : admissible c x u v
        · exact ih (push_valid ok yes arc) (by simpa only [if_pos arc] using h)
        · exact ih ok (by simpa only [if_neg arc] using h)
    · rename_i no
      cases h
      exact ⟨ok,no⟩

private def updateCursor {n : ℕ} (current : Cursors n) (u : Vertices n)
    (tail : List (Vertices n)) : Cursors n := fun v => if v = u then tail else current v

/-- Move-to-front with one saved neighbor cursor per internal vertex. -/
def scanFront (c : Matrix n) (s t : Vertices n) (dischargeFuel : ℕ) :
    ℕ → List (Vertices n) → List (Vertices n) → State n → Cursors n → Option (State n)
  | _, _, [], x, _ => if (step c s t x).isNone then some x else none
  | 0, _, _::_, _, _ => none
  | fuel+1, before, u::after, x, cursors =>
    match scanDischarge c s t u dischargeFuel x (cursors u) with
    | none => none
    | some (y,tail) =>
      let remaining := updateCursor cursors u tail
      if x.height u < y.height u
      then scanFront c s t dischargeFuel fuel [u] (before++after) y remaining
      else scanFront c s t dischargeFuel fuel (before++[u]) after y remaining

theorem scanFront_correct {c : Matrix n} {s t : Vertices n} {fuel dischargeFuel : ℕ}
    {before after : List (Vertices n)} {x y : State n} {cursors : Cursors n}
    (ok : Valid c s t x)
    (h : scanFront c s t dischargeFuel fuel before after x cursors = some y) :
    Maximum c y.flow s t := by
  induction fuel generalizing before after x y cursors with
  | zero =>
    cases after with
    | nil =>
      simp only [scanFront] at h
      split at h
      · rename_i no
        cases h
        exact inactive_maximum ok (step_none (Option.isNone_iff_eq_none.mp no))
      · contradiction
    | cons u after => simp [scanFront] at h
  | succ fuel ih =>
    cases after with
    | nil =>
      simp only [scanFront] at h
      split at h
      · rename_i no
        cases h
        exact inactive_maximum ok (step_none (Option.isNone_iff_eq_none.mp no))
      · contradiction
    | cons u after =>
      simp only [scanFront] at h
      split at h
      · contradiction
      · rename_i z tail eq
        have valid := (scanDischarge_spec ok eq).1
        split at h <;> exact ih valid h

def relabelToFrontScan (c : Matrix n) (s t : Vertices n) (fuel dischargeFuel : ℕ) :
    Option (State n) :=
  scanFront c s t dischargeFuel fuel [] ((List.finRange n).filter (fun u => u ≠ s ∧ u ≠ t))
    (initial c s) (fun _ => List.finRange n)

theorem relabelToFrontScan_correct {c : Matrix n} {s t : Vertices n} {fuel dischargeFuel : ℕ}
    {y : State n} (ne : s ≠ t) (cap : ∀ u v, 0 ≤ c u v)
    (h : relabelToFrontScan c s t fuel dischargeFuel = some y) :
    Maximum c y.flow s t :=
  scanFront_correct (initial_valid c s t ne cap) h

end CLRS.MaximumFlow.Push
