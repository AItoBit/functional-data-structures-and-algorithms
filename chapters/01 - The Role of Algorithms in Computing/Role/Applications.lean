import Role.Algorithms

/-! Worked models for the open-ended exercises in §§1.1–1.2. -/

namespace CLRS.Role

/-! ## Exercise 1.1-1 · Ordering invoices by due date -/

structure Invoice where
  dueDay : Nat
  reference : Nat
  deriving DecidableEq, Repr

def invoicesByDueDate (xs : List Invoice) : List Invoice :=
  xs.mergeSort (fun a b => decide (a.dueDay ≤ b.dueDay))

theorem invoicesByDueDate_spec (xs : List Invoice) :
    (invoicesByDueDate xs).Perm xs ∧
      (invoicesByDueDate xs).Pairwise (fun a b => a.dueDay ≤ b.dueDay) := by
  refine ⟨List.mergeSort_perm xs _, ?_⟩
  simpa only [decide_eq_true_eq] using
    (List.sorted_mergeSort (le := fun (a b : Invoice) => decide (a.dueDay ≤ b.dueDay))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => le_total a.dueDay b.dueDay)
      xs)

/-! ## Exercise 1.1-2 · Time and auxiliary space as separate resources -/

structure Resources where
  steps : Nat
  auxiliaryCells : Nat

def UsesNoMore (a b : Resources) : Prop :=
  a.steps ≤ b.steps ∧ a.auxiliaryCells ≤ b.auxiliaryCells

theorem usesNoMore_trans {a b c : Resources} (hab : UsesNoMore a b)
    (hbc : UsesNoMore b c) : UsesNoMore a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- Two implementations can be incomparable when both resources matter. -/
example : ¬ UsesNoMore ⟨10, 4⟩ ⟨20, 1⟩ ∧ ¬ UsesNoMore ⟨20, 1⟩ ⟨10, 4⟩ := by
  unfold UsesNoMore
  decide

/-! ## Exercise 1.1-3 · Lists and sequential access -/

variable {α : Type*}

/-- Count inspected cons cells when indexing a singly linked list. -/
def listIndexCost : Nat → List α → Nat
  | _, [] => 0
  | 0, _ :: _ => 1
  | k + 1, _ :: xs => 1 + listIndexCost k xs

theorem listIndexCost_valid (k : Nat) (xs : List α) (h : k < xs.length) :
    listIndexCost k xs = k + 1 := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk : k < xs.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h
      rw [listIndexCost, ih k hk]
      omega

/-- Consing a new head leaves the old list available as the tail. -/
theorem prepend_observations (x : α) (xs : List α) :
    (x :: xs).head? = some x ∧ (x :: xs).tail = xs := ⟨rfl, rfl⟩

/-! ## Exercise 1.1-5 · Exact decisions versus approximate optimization -/

def MinimumCost (options : List Nat) (cost : Nat) : Prop :=
  cost ∈ options ∧ ∀ x ∈ options, cost ≤ x

/-- The factor 105/100 is an allowed quality threshold in this example. -/
def WithinFivePercent (optimal actual : Nat) : Prop := 100 * actual ≤ 105 * optimal

/-- A cheapest procurement plan decides whether any available plan meets a hard budget. -/
theorem feasible_iff_minimum_meets_budget {xs : List Nat} {optimal budget : Nat}
    (h : MinimumCost xs optimal) :
    (∃ x ∈ xs, x ≤ budget) ↔ optimal ≤ budget :=
  ⟨fun ⟨x, hx, hb⟩ => (h.2 x hx).trans hb, fun hb => ⟨optimal, h.1, hb⟩⟩

/-- A 104-minute route is acceptable with a 5% tolerance at a 100-minute optimum.
At a hard budget of 100 units, the corresponding cost of 104 is infeasible. -/
example : MinimumCost [104, 100, 120] 100 ∧ WithinFivePercent 100 104 ∧ ¬ 104 ≤ 100 := by
  simp [MinimumCost, WithinFivePercent]

/-! ## Exercise 1.2-1 · Earliest feasible transit departure -/

private def firstAtOrAfter (ready : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if ready ≤ x then some x else firstAtOrAfter ready xs

private theorem firstAtOrAfter_some (ready : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·))
    {result : Nat} (hr : firstAtOrAfter ready xs = some result) :
    result ∈ xs ∧ ready ≤ result ∧ ∀ x ∈ xs, ready ≤ x → result ≤ x := by
  induction xs with
  | nil => simp [firstAtOrAfter] at hr
  | cons next xs ih =>
    have hp := List.pairwise_cons.mp h
    by_cases hready : ready ≤ next
    · simp [firstAtOrAfter, hready] at hr
      subst result
      refine ⟨by simp, hready, ?_⟩
      intro x hx _
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact hp.1 x hx
    · obtain ⟨hm, ha, hmin⟩ := ih hp.2 (by simpa [firstAtOrAfter, hready] using hr)
      refine ⟨List.mem_cons_of_mem _ hm, ha, ?_⟩
      intro x hx hwhen
      rcases List.mem_cons.mp hx with rfl | hx
      · contradiction
      · exact hmin x hx hwhen

private theorem firstAtOrAfter_none (ready : Nat) (xs : List Nat) :
    firstAtOrAfter ready xs = none ↔ ∀ x ∈ xs, x < ready := by
  induction xs with
  | nil => simp [firstAtOrAfter]
  | cons next xs ih =>
    by_cases hready : ready ≤ next
    · simp [firstAtOrAfter, hready, not_lt_of_ge hready]
    · simp [firstAtOrAfter, hready, ih, lt_of_not_ge hready]

/-- Sort a timetable and return the first departure the traveler can catch. -/
def nextDeparture (ready : Nat) (departures : List Nat) : Option Nat :=
  firstAtOrAfter ready (sortValues departures)

theorem nextDeparture_some (ready : Nat) (departures : List Nat) {result : Nat}
    (h : nextDeparture ready departures = some result) :
    result ∈ departures ∧ ready ≤ result ∧
      ∀ x ∈ departures, ready ≤ x → result ≤ x := by
  obtain ⟨hm, ht, hbest⟩ := firstAtOrAfter_some ready _ (sortValues_sorted departures) h
  have hp := sortValues_perm departures
  exact ⟨hp.mem_iff.mp hm, ht, fun x hx => hbest x (hp.mem_iff.mpr hx)⟩

theorem nextDeparture_none (ready : Nat) (departures : List Nat) :
    nextDeparture ready departures = none ↔ ∀ x ∈ departures, x < ready := by
  unfold nextDeparture
  rw [firstAtOrAfter_none]
  have hp := sortValues_perm departures
  exact ⟨fun h x hx => h x (hp.mem_iff.mpr hx), fun h x hx => h x (hp.mem_iff.mp hx)⟩

end CLRS.Role
