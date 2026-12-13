import MaximumFlow.Network
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CLRS.MaximumFlow.Consulting

open scoped BigOperators

variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]

/-- Expert and job sets record the vertices on the sink side. -/
def Allowed (requires : J → A → Prop) (experts : Finset A) (jobs : Finset J) : Prop :=
  ∀ j ∈ jobs, ∀ a, requires j a → a ∈ experts

def profit (cost : A → ℤ) (revenue : J → ℤ)
    (experts : Finset A) (jobs : Finset J) : ℤ :=
  (∑ j ∈ jobs, revenue j) - ∑ a ∈ experts, cost a

def unpaid (cost : A → ℤ) (revenue : J → ℤ)
    (experts : Finset A) (jobs : Finset J) : ℤ :=
  (∑ a ∈ experts, cost a) + ∑ j ∈ Finset.univ \ jobs, revenue j

def violations (requires : J → A → Prop) [DecidableRel requires]
    (experts : Finset A) (jobs : Finset J) : ℤ :=
  ∑ j ∈ jobs, ∑ a ∈ Finset.univ \ experts, if requires j a then 1 else 0

def penaltyCost (cost : A → ℤ) (revenue : J → ℤ) (requires : J → A → Prop)
    [DecidableRel requires] (experts : Finset A) (jobs : Finset J) : ℤ :=
  unpaid cost revenue experts jobs + ((∑ j, revenue j) + 1) * violations requires experts jobs

omit [Fintype A] [DecidableEq A] in
theorem unpaid_eq_total_sub_profit (cost : A → ℤ) (revenue : J → ℤ)
    (experts : Finset A) (jobs : Finset J) :
    unpaid cost revenue experts jobs = (∑ j, revenue j) - profit cost revenue experts jobs := by
  rw [unpaid, profit]
  have h := Finset.sum_sdiff (f := revenue) (Finset.subset_univ jobs)
  omega

omit [Fintype J] [DecidableEq J] in
theorem violations_nonneg (requires : J → A → Prop) [DecidableRel requires]
    (experts : Finset A) (jobs : Finset J) : 0 ≤ violations requires experts jobs := by
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro a ha
  split <;> decide

omit [Fintype J] [DecidableEq J] in
theorem violations_eq_zero (requires : J → A → Prop) [DecidableRel requires]
    (experts : Finset A) (jobs : Finset J) :
    violations requires experts jobs = 0 ↔ Allowed requires experts jobs := by
  unfold violations
  constructor
  · intro h j hj a har
    by_contra ha
    have row := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg (fun a _ => by split <;> decide))).mp h j hj
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => by split <;> decide)).mp row a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)
    simp [har] at each
  · intro h
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro a ha
    simp [show ¬ requires j a from fun e => (Finset.mem_sdiff.mp ha).2 (h j hj a e)]

/-- There is a cut of cost at most total revenue (accept nothing).
A penalty of total revenue plus one excludes every missing prerequisite. -/
theorem optimal_cut (cost : A → ℤ) (revenue : J → ℤ) (requires : J → A → Prop)
    [DecidableRel requires] (hc : ∀ a, 0 ≤ cost a) (hr : ∀ j, 0 ≤ revenue j)
    (experts : Finset A) (jobs : Finset J)
    (hmin : ∀ es js, penaltyCost cost revenue requires experts jobs ≤
      penaltyCost cost revenue requires es js) :
    Allowed requires experts jobs ∧
      ∀ es js, Allowed requires es js → profit cost revenue es js ≤ profit cost revenue experts jobs := by
  have limit : penaltyCost cost revenue requires experts jobs ≤ ∑ j, revenue j := by
    simpa [penaltyCost, unpaid, violations] using hmin ∅ ∅
  have av : violations requires experts jobs = 0 := by
    by_contra nv
    have positive : 1 ≤ violations requires experts jobs := by
      have := violations_nonneg requires experts jobs
      omega
    have nonneg : 0 ≤ unpaid cost revenue experts jobs := by
      exact add_nonneg (Finset.sum_nonneg fun a _ => hc a) (Finset.sum_nonneg fun j _ => hr j)
    have total : 0 ≤ ∑ j, revenue j := Finset.sum_nonneg fun j _ => hr j
    have large := Int.mul_le_mul_of_nonneg_left positive
      (show 0 ≤ (∑ j, revenue j) + 1 by omega)
    rw [mul_one] at large
    unfold penaltyCost at limit
    omega
  refine ⟨(violations_eq_zero _ _ _).mp av, ?_⟩
  intro es js h
  have compare := hmin es js
  simp only [penaltyCost, av, (violations_eq_zero _ _ _).mpr h, mul_zero, add_zero,
    unpaid_eq_total_sub_profit] at compare
  omega

abbrev Vertex (A J : Type*) := Option (Option (A ⊕ J))

def capacity (cost : A → ℤ) (revenue : J → ℤ) (requires : J → A → Prop)
    [DecidableRel requires] : Matrix (Vertex A J) ℤ
  | none, some (some (.inl a)) => cost a
  | some (some (.inr j)), some none => revenue j
  | some (some (.inl a)), some (some (.inr j)) => if requires j a then (∑ j, revenue j) + 1 else 0
  | _, _ => 0

noncomputable def sourceSide (experts : Finset A) (jobs : Finset J) : Finset (Vertex A J) := by
  classical
  exact Finset.univ.filter fun
    | none => True
    | some none => False
    | some (some (.inl a)) => a ∉ experts
    | some (some (.inr j)) => j ∉ jobs

private theorem zero_ite {P : Prop} [Decidable P] (z : ℤ) :
    (if P then 0 else z) = if ¬ P then z else 0 := by
  by_cases h : P <;> simp [h]

private theorem sum_cut_univ {U : Type*} [Fintype U] [DecidableEq U]
    (c : Matrix U ℤ) (S : Finset U) :
    cutCapacity c S = ∑ u, if u ∈ S then ∑ v, if v ∈ S then 0 else c u v else 0 := by
  unfold cutCapacity
  rw [← Finset.sum_filter]
  apply Finset.sum_congr (by ext u; simp)
  intro u hu
  rw [Finset.mem_filter] at hu
  simp_rw [zero_ite]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr (by ext v; simp) fun _ _ => rfl

theorem cutCapacity_sourceSide (cost : A → ℤ) (revenue : J → ℤ) (requires : J → A → Prop)
    [DecidableRel requires] (experts : Finset A) (jobs : Finset J) :
    cutCapacity (capacity cost revenue requires) (sourceSide experts jobs) =
      penaltyCost cost revenue requires experts jobs := by
  classical
  rw [sum_cut_univ]
  simp only [sourceSide, Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.sum_option, Fintype.sum_sum_type, capacity]
  simp only [if_true, if_false, ite_not, Finset.sum_const_zero, zero_add, add_zero]
  simp only [ite_self, Finset.sum_const_zero, zero_add, add_zero]
  let M : ℤ := (∑ j, revenue j) + 1
  change (∑ a, if a ∈ experts then cost a else 0) +
    ((∑ a, if a ∈ experts then 0 else
        ∑ j, if j ∈ jobs then if requires j a then M else 0 else 0) +
      ∑ j, if j ∈ jobs then 0 else revenue j) = _
  have costs : (∑ a, if a ∈ experts then cost a else 0) = ∑ a ∈ experts, cost a := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext a; simp) fun _ _ => rfl
  have lost : (∑ j, if j ∈ jobs then 0 else revenue j) =
      ∑ j ∈ Finset.univ \ jobs, revenue j := by
    simp_rw [zero_ite]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have crossing : (∑ a, if a ∈ experts then 0 else
        ∑ j, if j ∈ jobs then if requires j a then M else 0 else 0) =
        M * violations requires experts jobs := by
    simp_rw [zero_ite]
    rw [← Finset.sum_filter]
    have e : (∑ a ∈ {a | a ∉ experts}, ∑ j, if j ∈ jobs then if requires j a then M else 0 else 0) =
        ∑ a ∈ Finset.univ \ experts, ∑ j ∈ jobs, if requires j a then M else 0 := by
      apply Finset.sum_congr (by ext a; simp)
      intro a ha
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    rw [e]
    rw [Finset.sum_comm]
    unfold violations
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro a ha
    split <;> simp_all
  rw [costs, lost, crossing]
  unfold penaltyCost unpaid M
  omega

def chosenExperts (S : Finset (Vertex A J)) : Finset A :=
  Finset.univ.filter fun a => some (some (.inl a)) ∉ S

def chosenJobs (S : Finset (Vertex A J)) : Finset J :=
  Finset.univ.filter fun j => some (some (.inr j)) ∉ S

theorem sourceSide_chosen (S : Finset (Vertex A J)) (hs : none ∈ S) (ht : some none ∉ S) :
    sourceSide (chosenExperts S) (chosenJobs S) = S := by
  ext u
  rcases u with _ | (_ | a | j)
  · simpa [sourceSide] using hs
  · simpa [sourceSide] using ht
  · simp [sourceSide, chosenExperts]
  · simp [sourceSide, chosenJobs]

theorem cutToOptimalPlan (cost : A → ℤ) (revenue : J → ℤ) (requires : J → A → Prop)
    [DecidableRel requires] (hc : ∀ a, 0 ≤ cost a) (hr : ∀ j, 0 ≤ revenue j)
    (S : Finset (Vertex A J)) (hs : none ∈ S) (ht : some none ∉ S)
    (hmin : ∀ T : Finset (Vertex A J), none ∈ T → some none ∉ T →
      cutCapacity (capacity cost revenue requires) S ≤ cutCapacity (capacity cost revenue requires) T) :
    Allowed requires (chosenExperts S) (chosenJobs S) ∧
      (∀ es js, Allowed requires es js →
        profit cost revenue es js ≤ profit cost revenue (chosenExperts S) (chosenJobs S)) ∧
      profit cost revenue (chosenExperts S) (chosenJobs S) =
        (∑ j, revenue j) - cutCapacity (capacity cost revenue requires) S := by
  have placement : ∀ es js, penaltyCost cost revenue requires (chosenExperts S) (chosenJobs S) ≤
      penaltyCost cost revenue requires es js := by
    intro es js
    rw [← cutCapacity_sourceSide, sourceSide_chosen S hs ht, ← cutCapacity_sourceSide]
    apply hmin
    · simp [sourceSide]
    · simp [sourceSide]
  have opt := optimal_cut cost revenue requires hc hr _ _ placement
  refine ⟨opt.1, opt.2, ?_⟩
  have he := cutCapacity_sourceSide cost revenue requires (chosenExperts S) (chosenJobs S)
  rw [sourceSide_chosen S hs ht, penaltyCost,
    (violations_eq_zero _ _ _).mpr opt.1, mul_zero, add_zero, unpaid_eq_total_sub_profit] at he
  omega

omit [DecidableEq A] [DecidableEq J] in
theorem vertex_count :
    Fintype.card (Vertex A J) = Fintype.card A + Fintype.card J + 2 := by
  simp [Vertex, Fintype.card_sum, Fintype.card_option]

end CLRS.MaximumFlow.Consulting
