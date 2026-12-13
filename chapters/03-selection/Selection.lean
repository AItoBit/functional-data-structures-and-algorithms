import Selection.Spec
import Selection.Quick
import Selection.Pivot
import Selection.Recurrence
import Selection.Algorithm
import Selection.Exercises

/-! Chapter 3 · Selection, by Manuel Eberl. -/

namespace FunctionalDataStructures.Selection

variable {α : Type*} [LinearOrder α]

/-- The executable algorithm satisfies the chapter's rank specification. -/
theorem momSelect_rank {k : Nat} {xs : List α} {x : α}
    (h : momSelect k xs = some x) :
    (lower x xs).length ≤ k ∧ (upper x xs).length < xs.length - k := by
  rw [momSelect_correct] at h
  exact select_rank h

theorem momSelect_eq_none {k : Nat} {xs : List α} :
    momSelect k xs = none ↔ xs.length ≤ k := by
  rw [momSelect_correct]
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx⟩ := select_some_of_lt (Nat.lt_of_not_ge hn)
    rw [h] at hx
    contradiction
  · intro h
    cases hs : select k xs with
    | none => rfl
    | some x => exact (Nat.not_lt_of_ge h (select_index_lt hs)).elim

end FunctionalDataStructures.Selection
