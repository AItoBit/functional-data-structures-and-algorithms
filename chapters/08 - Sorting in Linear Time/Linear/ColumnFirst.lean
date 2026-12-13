import Linear.ColumnNetwork

namespace CLRS.Linear.Column

/-- At the first position of disagreement with the sorted permutation,
the algorithm put a strictly greater value there. Shared earlier
entries can be canceled from the permutation. -/
theorem first_wrong {α : Type*} [LinearOrder α] {xs sorted : List α}
    (h : xs.Perm sorted) (hs : sorted.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < xs.length) (hj : i < sorted.length)
    (earlier : ∀ j, (hle : j < i) → xs[j]'(by omega) = sorted[j]'(by omega))
    (different : xs[i] ≠ sorted[i]) : sorted[i] < xs[i] := by
  induction i generalizing xs sorted with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      cases sorted with
      | nil => simp at hj
      | cons y ys =>
        change x ≠ y at different
        change y < x
        have m := h.mem_iff.mp (List.mem_cons_self (a := x) (l := xs))
        rcases List.mem_cons.mp m with e|e
        · exact False.elim (different e)
        · exact ((List.pairwise_cons.mp hs).1 x e).lt_of_ne different.symm
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      cases sorted with
      | nil => simp at hj
      | cons y ys =>
        have e : x = y := earlier 0 (by omega)
        subst y
        exact ih (List.Perm.cons_inv h) (List.pairwise_cons.mp hs).2
          (by simpa using hi) (by simpa using hj)
          (fun j hj => earlier (j+1) (by omega)) different

end CLRS.Linear.Column
