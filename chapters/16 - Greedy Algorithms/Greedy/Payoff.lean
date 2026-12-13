import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.Greedy.Payoff

/-- Pair the factors in order and multiply the resulting products. -/
def payoff (xs ys : List ℕ) : ℕ := (List.zipWith (· * ·) xs ys).prod

theorem payoff_eq (xs ys : List ℕ) (h : xs.length = ys.length) :
    payoff xs ys = xs.prod * ys.prod := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [payoff]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      change (x * y) * payoff xs ys = (x * xs.prod) * (y * ys.prod)
      rw [ih ys h]
      ac_rfl

theorem any_assignment_optimal {xs ys assigned : List ℕ}
    (h : xs.length = ys.length) (p : assigned.Perm ys) :
    payoff xs assigned = payoff xs ys := by
  rw [payoff_eq xs assigned (h.trans p.length_eq.symm), payoff_eq xs ys h, p.prod_eq]

end CLRS.Greedy.Payoff
