import OrderStats.DetCost

/-! # Exact quarter margins and the groups-of-three recurrence -/
namespace CLRS.OrderStats.Det

variable {α : Type*} [LinearOrder α]

theorem le_split (p : α) (xs : List α) :
    countLE p xs = countLT p xs + xs.count p := by
  induction xs with
  | nil => simp [countLE,countLT]
  | cons a xs ih =>
    rcases lt_trichotomy a p with h|rfl|h
    · simp [countLE,countLT,List.countP_cons,List.count_cons,h,h.le,h.ne,h.ne.symm] at *
      omega
    · simp [countLE,countLT,List.countP_cons,List.count_cons] at *
      omega
    · simp [countLE,countLT,List.countP_cons,List.count_cons,not_le_of_gt h,not_lt_of_ge h.le,h.ne,h.ne.symm] at *
      exact ih
  
theorem ge_split (p : α) (xs : List α) :
    countGE p xs = (high p xs).length + xs.count p := by
  have E := ge_low p xs
  have H := split_length p xs
  have S := le_split p xs
  omega

/-- Exercise 9.3-2. Distinctness leaves only the pivot itself to
subtract from each of the certified non-strict sides. -/
theorem quarter_strict (xs : List α) (hn : 140 ≤ xs.length) (distinct : xs.Nodup)
    {p : α} (hp : IsRank (medians 5 xs) (((medians 5 xs).length-1)/2) p) :
    (xs.length+3)/4 ≤ (low p xs).length ∧ (xs.length+3)/4 ≤ (high p xs).length := by
  have hc := List.count_eq_one_of_mem distinct (medians_mem (by decide : 0 < 5) (rank_mem hp))
  have EL := le_split p xs
  have ER := ge_split p xs
  rw [countLT_eq] at EL
  obtain ⟨hl,hr⟩ := pivot_bound 5 (by decide) xs hp
  simp only [medians_length,groups_length 5 (by decide)] at hl hr
  omega

/-- The immediate rank certificate for groups of three. It gives
child budgets asymptotic to n/3 and 2n/3, with no strict slack. -/
theorem pivot_three (xs : List α) {p : α}
    (h : IsRank (medians 3 xs) (((medians 3 xs).length-1)/2) p) :
    3*(low p xs).length ≤ 2*xs.length+6 ∧
    3*(high p xs).length ≤ 2*xs.length+6 := by
  obtain ⟨hl,hr⟩ := pivot_bound 3 (by decide) xs h
  have HL := split_length p xs
  have HR := ge_low p xs
  rw [countLT_eq] at HR
  simp only [medians_length,groups_length 3 (by decide)] at hl hr
  omega

/-- The usual two-child upper-bound substitution with sizes m and 2m
cannot absorb even one extra unit of work. This is a fact about the
recurrence bound and does not give a superlinear lower bound on SELECT. -/
theorem no_linear_slack (c m : ℕ) :
    ¬ c*m + c*(2*m) + 1 ≤ c*(3*m) := by
  have E : c*m + c*(2*m) = c*(3*m) := by ring
  omega

end CLRS.OrderStats.Det
