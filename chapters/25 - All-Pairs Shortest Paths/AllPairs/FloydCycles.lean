import AllPairs.Floyd

namespace CLRS.AllPairs.Floyd

/-- If all final diagonal entries are nonnegative, the smaller stages
have nonnegative diagonals as well. This supplies the pivot normalization
hypothesis inductively, without assuming the conclusion about cycles. -/
theorem recurrence_of_clean_diagonal [DecidableEq α] (w : Weights α) (ps : List α)
    (clean : ∀ a, ¬ AtMost (recurrence w ps a a) (-1))
    (a b : α) (d : ℤ) :
    AtMost (recurrence w ps a b) d ↔ Lower w ps a b d := by
  induction ps generalizing a b d with
  | nil => exact initial_correct w a b d
  | cons k ks ih =>
    have cp : ∀ x, ¬ AtMost (recurrence w ks x x) (-1) := by
      intro x h
      apply clean x
      exact (atMost_least _ _ _).mpr (.inl h)
    have nn (c : ℤ) (p : Via w ks k k c) : 0 ≤ c := by
      by_contra h
      exact cp k ((ih cp k k (-1)).mpr ⟨c,p,by omega⟩)
    simp only [recurrence,List.foldr_cons,pivot,atMost_least,atMost_plus]
    change (AtMost (recurrence w ks a b) d ∨ ∃ x y,
      AtMost (recurrence w ks a k) x ∧ AtMost (recurrence w ks k b) y ∧ x+y ≤ d) ↔ _
    simp only [ih cp, lower_pivot ks k a b d nn]

def negativeDiagonal (d : Matrix n) : Bool :=
  (List.finRange n).any fun a =>
    match view d a a with
    | none => false
    | some c => decide (c < 0)

theorem negativeDiagonal_spec (d : Matrix n) :
    negativeDiagonal d = true ↔ ∃ a, AtMost (view d a a) (-1) := by
  simp only [negativeDiagonal,List.any_eq_true,List.mem_finRange,true_and]
  apply exists_congr
  intro a
  cases h : view d a a with
  | none => simp [AtMost]
  | some d => simp [AtMost]; omega

theorem clean_run_iff (w : Weights (Fin n)) :
    negativeDiagonal (run w) = false ↔ NoNegativeClosed w := by
  constructor
  · intro no a d p
    have clean (i : Fin n) : ¬ AtMost (recurrence w (List.finRange n).reverse i i) (-1) := by
      intro h
      have hh := (negativeDiagonal_spec (run w)).mpr ⟨i,by
        rw [run,indexed_agrees]
        exact h⟩
      simp [no] at hh
    by_contra neg
    exact clean a ((recurrence_of_clean_diagonal w _ clean a a (-1)).mpr
      ⟨d,p.admissible.mono (fun k _ => by simp),by omega⟩)
  · intro ok
    cases e : negativeDiagonal (run w) with
    | false => rfl
    | true =>
      obtain ⟨a,h⟩ := (negativeDiagonal_spec (run w)).mp e
      obtain ⟨d,p,l⟩ := (run_correct w ok a a (-1)).mp h
      have := ok a d p
      omega

theorem negative_cycle_iff (w : Weights (Fin n)) :
    negativeDiagonal (run w) = true ↔ ∃ a d, Walk w a a d ∧ d < 0 := by
  classical
  rw [← Bool.not_eq_false,clean_run_iff]
  unfold NoNegativeClosed
  push_neg
  aesop

end CLRS.AllPairs.Floyd
