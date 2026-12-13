import MaximumFlow.NetworkTerminals

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

private theorem eq_of_le_of_sum_eq {a b : V → R} (h : ∀ v, a v ≤ b v)
    (e : (∑ v, a v) = ∑ v, b v) : a = b := by
  have z : (∑ v, (b v - a v)) = 0 := by rw [Finset.sum_sub_distrib, e, sub_self]
  funext v
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun w _ => sub_nonneg.mpr (h w))).mp z v (Finset.mem_univ _))).symm

/-- Full saturation of the new source and sink arcs recovers the prescribed
vertex supplies and demands. The total supply must equal the total demand. -/
theorem prescribed_terminals_iff (c : Matrix V R) (p q : V → R)
    (balance : (∑ v, p v) = ∑ v, q v) :
    (∃ f, TerminalFeasible c f p q p q) ↔
      ∃ g, Feasible (addTerminals c p q) g superSource superSink ∧
        value g superSource = ∑ v, p v := by
  constructor
  · rintro ⟨f, h⟩
    exact ⟨_, addTerminals_feasible h, value_addTerminals _ _ _⟩
  · rintro ⟨g, h, hvalue⟩
    let a : V → R := fun v => g superSource (original v)
    let b : V → R := fun v => g (original v) superSink
    have old : TerminalFeasible c (project g) p q a b := project_feasible h
    have aval : (∑ v, a v) = ∑ v, p v := by
      rw [← value_addTerminals (project g) a b, project_addTerminals h, hvalue]
    have ab : (∑ v, a v) = ∑ v, b v := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simp_rw [← old.balance]
      exact sum_net _
    have bval : (∑ v, b v) = ∑ v, q v := ab.symm.trans (aval.trans balance)
    have ea := eq_of_le_of_sum_eq old.supply_limit aval
    have eb := eq_of_le_of_sum_eq old.demand_limit bval
    rw [ea, eb] at old
    exact ⟨project g, old⟩

theorem terminals_value_le_supply {c : Matrix V R} {p q : V → R}
    {g : Matrix (Extended V) R}
    (h : Feasible (addTerminals c p q) g superSource superSink) :
    value g superSource ≤ ∑ v, p v := by
  rw [← project_addTerminals h, value_addTerminals]
  exact Finset.sum_le_sum fun v _ => (project_feasible h).supply_limit v

/-- A maximum-flow solution meets the prescribed amounts exactly when a flow
meeting those amounts exists. -/
theorem prescribed_terminals_iff_optimum {c : Matrix V R} {p q : V → R}
    {g : Matrix (Extended V) R}
    (h : Maximum (addTerminals c p q) g superSource superSink)
    (balance : (∑ v, p v) = ∑ v, q v) :
    (∃ f, TerminalFeasible c f p q p q) ↔ value g superSource = ∑ v, p v := by
  rw [prescribed_terminals_iff c p q balance]
  constructor
  · rintro ⟨g', h', eq⟩
    exact le_antisymm (terminals_value_le_supply h.1) (eq ▸ h.2 _ h')
  · intro eq
    exact ⟨g, h.1, eq⟩

end CLRS.MaximumFlow
