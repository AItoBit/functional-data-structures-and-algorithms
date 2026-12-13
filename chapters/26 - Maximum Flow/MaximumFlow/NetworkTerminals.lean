import MaximumFlow.Network
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]

/-- Two fresh terminals together with the original vertices. -/
abbrev Extended (V : Type*) := Option (Option V)
def superSource : Extended V := none
def superSink : Extended V := some none
def original (v : V) : Extended V := some (some v)

def addTerminals (f : Matrix V R) (supply demand : V → R) : Matrix (Extended V) R
  | none, some (some v) => supply v
  | some (some u), some none => demand u
  | some (some u), some (some v) => f u v
  | _, _ => 0

def project (g : Matrix (Extended V) R) : Matrix V R :=
  fun u v => g (original u) (original v)

omit [DecidableEq V] in
theorem net_addTerminals_old (f : Matrix V R) (p q : V → R) (v : V) :
    net (addTerminals f p q) (original v) = net f v - p v + q v := by
  simp only [net_eq_sub, original, Fintype.sum_option, addTerminals, zero_add]
  abel

omit [DecidableEq V] in
theorem value_addTerminals (f : Matrix V R) (p q : V → R) :
    value (addTerminals f p q) superSource = ∑ v, p v := by
  simp [value, net_eq_sub, superSource, Fintype.sum_option, addTerminals]

/-- Feasibility in a network whose original vertices may have prescribed
supplies and demands. The bound version allows any amount up to the
terminal capacities. -/
structure TerminalFeasible [LE R] (c f : Matrix V R) (P Q p q : V → R) : Prop where
  nonneg : ∀ u v, 0 ≤ f u v
  capacity : ∀ u v, f u v ≤ c u v
  supply_nonneg : ∀ v, 0 ≤ p v
  supply_limit : ∀ v, p v ≤ P v
  demand_nonneg : ∀ v, 0 ≤ q v
  demand_limit : ∀ v, q v ≤ Q v
  balance : ∀ v, net f v = p v - q v

omit [DecidableEq V] in
theorem addTerminals_feasible [Preorder R] {c f : Matrix V R} {P Q p q : V → R}
    (h : TerminalFeasible c f P Q p q) :
    Feasible (addTerminals c P Q) (addTerminals f p q) superSource superSink := by
  constructor
  · intro u v
    rcases u with _ | (_ | u) <;> rcases v with _ | (_ | v) <;>
      simp [addTerminals, h.nonneg, h.supply_nonneg, h.demand_nonneg]
  · intro u v
    rcases u with _ | (_ | u) <;> rcases v with _ | (_ | v) <;>
      simp [addTerminals, h.capacity, h.supply_limit, h.demand_limit]
  · intro v hs ht
    rcases v with _ | (_ | v)
    · exact (hs rfl).elim
    · exact (ht rfl).elim
    · rw [show (some (some v) : Extended V) = original v from rfl, net_addTerminals_old, h.balance]
      abel

omit [DecidableEq V] in
theorem project_addTerminals [PartialOrder R] {c : Matrix V R} {P Q : V → R}
    {g : Matrix (Extended V) R}
    (h : Feasible (addTerminals c P Q) g superSource superSink) :
    addTerminals (project g) (fun v => g superSource (original v))
      (fun v => g (original v) superSink) = g := by
  funext u v
  rcases u with _ | (_ | u) <;> rcases v with _ | (_ | v) <;>
    (first | rfl | exact (h.zero_of_capacity_zero rfl).symm)

omit [DecidableEq V] in
theorem project_feasible [PartialOrder R] {c : Matrix V R} {P Q : V → R}
    {g : Matrix (Extended V) R}
    (h : Feasible (addTerminals c P Q) g superSource superSink) :
    TerminalFeasible c (project g) P Q (fun v => g superSource (original v))
      (fun v => g (original v) superSink) := by
  refine ⟨fun u v => h.nonneg _ _, fun u v => h.capacity _ _, fun v => h.nonneg _ _,
    fun v => h.capacity _ _, fun v => h.nonneg _ _, fun v => h.capacity _ _, ?_⟩
  intro v
  have e := h.conserve (original v) (by simp [original, superSource])
    (by simp [original, superSink])
  nth_rw 1 [← project_addTerminals h] at e
  rw [net_addTerminals_old] at e
  calc
    _ = (net (project g) v - g superSource (original v) + g (original v) superSink) +
        (g superSource (original v) - g (original v) superSink) := by abel
    _ = _ := by rw [e, zero_add]

omit [DecidableEq V] in
theorem terminal_feasible_iff [PartialOrder R] (c : Matrix V R) (P Q : V → R) (z : R) :
    (∃ f p q, TerminalFeasible c f P Q p q ∧ (∑ v, p v) = z) ↔
      ∃ g, Feasible (addTerminals c P Q) g superSource superSink ∧ value g superSource = z := by
  constructor
  · rintro ⟨f, p, q, hf, e⟩
    exact ⟨addTerminals f p q, addTerminals_feasible hf, (value_addTerminals _ _ _).trans e⟩
  · rintro ⟨g, hg, e⟩
    refine ⟨project g, _, _, project_feasible hg, ?_⟩
    rw [← value_addTerminals (project g) _ (fun v => g (original v) superSink),
      project_addTerminals hg, e]

section Order
variable [PartialOrder R] [IsOrderedAddMonoid R]

def throughput (c : Matrix V R) : R := ∑ u, ∑ v, c u v

omit [DecidableEq V] in
/-- Each original vertex's net production or net consumption is bounded
by the finite total of the original capacities. -/
theorem finite_terminal_capacity {c f : Matrix V R}
    (nonneg : ∀ u v, 0 ≤ f u v) (capacity : ∀ u v, f u v ≤ c u v) (u : V) :
    net f u ≤ throughput c ∧ -net f u ≤ throughput c := by
  have nn (v w : V) : 0 ≤ c v w := (nonneg v w).trans (capacity v w)
  rw [net_eq_sub, neg_sub]
  constructor
  · calc
      _ ≤ ∑ v, f u v := sub_le_self _ (show (0:R) ≤ ∑ v, f v u from Finset.sum_nonneg fun v _ => nonneg v u)
      _ ≤ ∑ v, c u v := Finset.sum_le_sum fun v _ => capacity u v
      _ ≤ throughput c := Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun v _ => nn w v)
        (Finset.mem_univ _)
  · calc
      _ ≤ ∑ v, f v u := sub_le_self _ (Finset.sum_nonneg fun v _ => nonneg u v)
      _ ≤ ∑ v, c v u := Finset.sum_le_sum fun v _ => capacity v u
      _ ≤ throughput c := by
        unfold throughput
        rw [Finset.sum_comm]
        exact Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun v _ => nn v w)
          (Finset.mem_univ _)

/-- Finite replacements for the textbook's infinite terminal capacities. -/
def terminalCaps (c : Matrix V R) (S : Finset V) (v : V) : R :=
  if v ∈ S then throughput c else 0

def MultiFeasible (c f : Matrix V R) (S T : Finset V) : Prop :=
  (∀ u v, 0 ≤ f u v) ∧ (∀ u v, f u v ≤ c u v) ∧
  (∀ v ∈ S, 0 ≤ net f v) ∧ (∀ v ∈ T, net f v ≤ 0) ∧
  (∀ v ∉ S, v ∉ T → net f v = 0)

def multiValue (f : Matrix V R) (S : Finset V) : R := ∑ v ∈ S, net f v

theorem multi_terminal_feasible {c f : Matrix V R} {S T : Finset V}
    (apart : Disjoint S T) (h : MultiFeasible c f S T) :
    TerminalFeasible c f (terminalCaps c S) (terminalCaps c T)
      (fun v => if v ∈ S then net f v else 0) (fun v => if v ∈ T then -net f v else 0) := by
  obtain ⟨nn, cap, prod, cons, bal⟩ := h
  refine ⟨nn, cap, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; by_cases e : v ∈ S <;> simp [e, prod]
  · intro v; by_cases e : v ∈ S <;> simp [e, terminalCaps, (finite_terminal_capacity nn cap v).1]
  · intro v; by_cases e : v ∈ T <;> simp [e, cons]
  · intro v; by_cases e : v ∈ T <;> simp [e, terminalCaps, (finite_terminal_capacity nn cap v).2]
  · intro v
    by_cases sv : v ∈ S <;> by_cases tv : v ∈ T
    · exact (Finset.disjoint_left.mp apart sv tv).elim
    · simp [sv, tv]
    · simp [sv, tv]
    · simp [sv, tv, bal v sv tv]

theorem terminal_multi_feasible {c f : Matrix V R} {S T : Finset V} {p q : V → R}
    (apart : Disjoint S T)
    (h : TerminalFeasible c f (terminalCaps c S) (terminalCaps c T) p q) :
    MultiFeasible c f S T ∧ (∑ v, p v) = multiValue f S := by
  have p_zero (v : V) (e : v ∉ S) : p v = 0 :=
    le_antisymm (by simpa [terminalCaps,e] using h.supply_limit v) (h.supply_nonneg v)
  have q_zero (v : V) (e : v ∉ T) : q v = 0 :=
    le_antisymm (by simpa [terminalCaps,e] using h.demand_limit v) (h.demand_nonneg v)
  have p_eq (v : V) (e : v ∈ S) : p v = net f v := by
    rw [h.balance, q_zero v (Finset.disjoint_left.mp apart e), sub_zero]
  have q_eq (v : V) (e : v ∈ T) : q v = -net f v := by
    rw [h.balance, p_zero v (Finset.disjoint_left.mp apart.symm e), zero_sub, neg_neg]
  refine ⟨⟨h.nonneg,h.capacity,?_,?_,?_⟩, ?_⟩
  · intro v e; rw [← p_eq v e]; exact h.supply_nonneg _
  · intro v e; rw [h.balance, p_zero v (Finset.disjoint_left.mp apart.symm e), zero_sub]
    exact neg_nonpos.mpr (h.demand_nonneg v)
  · intro v e e'; simp [h.balance, p_zero v e, q_zero v e']
  · calc
      _ = ∑ v ∈ S, p v := (Finset.sum_subset (Finset.subset_univ S) fun v _ => p_zero v).symm
      _ = _ := Finset.sum_congr rfl fun v => p_eq v

theorem multi_value_equivalence (c : Matrix V R) {S T : Finset V} (apart : Disjoint S T) (z : R) :
    (∃ f, MultiFeasible c f S T ∧ multiValue f S = z) ↔
      ∃ g, Feasible (addTerminals c (terminalCaps c S) (terminalCaps c T)) g superSource superSink ∧
        value g superSource = z := by
  rw [← terminal_feasible_iff]
  constructor
  · rintro ⟨f, hf, e⟩
    let h := multi_terminal_feasible apart hf
    exact ⟨f,_,_,h,(terminal_multi_feasible apart h).2.trans e⟩
  · rintro ⟨f,p,q,h,e⟩
    have k := terminal_multi_feasible apart h
    exact ⟨f,k.1,k.2.symm.trans e⟩

end Order

end CLRS.MaximumFlow
