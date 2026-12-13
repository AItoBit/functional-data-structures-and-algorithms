import Mathlib.Algebra.Order.Ring.Nat

/-!
Chapter 1, §1.1. A problem is a relation between inputs and outputs.
The step model makes halting and correctness separate proof obligations.
-/

namespace CLRS.Role

universe u v w

def SolvesRelation {Input : Type u} {Output : Type v}
    (spec : Input → Output → Prop) (algorithm : Input → Output) : Prop :=
  ∀ input, spec input (algorithm input)

/-- Each step either continues with a new state or terminates with an output. -/
def run {State : Type u} {Output : Type v} (step : State → Sum State Output) :
    Nat → State → Option Output
  | 0, _ => none
  | fuel + 1, state =>
    match step state with
    | .inl next => run step fuel next
    | .inr output => some output

theorem run_result_unique {State : Type u} {Output : Type v}
    (step : State → Sum State Output) (fuel₁ fuel₂ : Nat) (state : State)
    {x y : Output} (hx : run step fuel₁ state = some x)
    (hy : run step fuel₂ state = some y) : x = y := by
  induction fuel₁ generalizing state fuel₂ with
  | zero => simp [run] at hx
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => simp [run] at hy
    | succ fuel₂ =>
      cases h : step state with
      | inl next =>
        simp only [run, h] at hx hy
        exact ih fuel₂ next hx hy
      | inr out =>
        simp only [run, h, Option.some.injEq] at hx hy
        exact hx.symm.trans hy

def SolvesWithSteps {Input : Type u} {State : Type v} {Output : Type w}
    (spec : Input → Output → Prop) (initial : Input → State)
    (step : State → Sum State Output) : Prop :=
  ∀ input, ∃ fuel result, run step fuel (initial input) = some result ∧ spec input result

theorem solvesWithSteps_iff {Input : Type u} {State : Type v} {Output : Type w}
    (spec : Input → Output → Prop) (initial : Input → State)
    (step : State → Sum State Output) :
    SolvesWithSteps spec initial step ↔
      (∀ input, ∃ fuel result, run step fuel (initial input) = some result) ∧
      (∀ input fuel result, run step fuel (initial input) = some result → spec input result) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro input
      obtain ⟨fuel, result, hr, _⟩ := h input
      exact ⟨fuel, result, hr⟩
    · intro input fuel result hr
      obtain ⟨fuel', result', hr', hs⟩ := h input
      have he := run_result_unique step fuel fuel' (initial input) hr hr'
      exact he.symm ▸ hs
  · rintro ⟨halts, sound⟩ input
    obtain ⟨fuel, result, hr⟩ := halts input
    exact ⟨fuel, result, hr, sound input fuel result hr⟩

section Sorting

variable {α : Type u} [LinearOrder α]

/-- §1.1 sorting specification: permutation and nondecreasing order. -/
def SortingProblem (input output : List α) : Prop :=
  output.Perm input ∧ output.Pairwise (· ≤ ·)

def sortValues (xs : List α) : List α :=
  List.mergeSort xs (fun x y => decide (x ≤ y))

theorem sortValues_perm (xs : List α) : (sortValues xs).Perm xs :=
  List.mergeSort_perm xs _

theorem sortValues_sorted (xs : List α) : (sortValues xs).Pairwise (· ≤ ·) := by
  simpa only [decide_eq_true_eq] using
    (List.sorted_mergeSort (le := fun (x y : α) => decide (x ≤ y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total) xs)

theorem sortValues_solves : SolvesRelation (@SortingProblem α _) sortValues :=
  fun xs => ⟨sortValues_perm xs, sortValues_sorted xs⟩

/-- A single step inserts the next pending item, or returns the accumulated list. -/
def insertionStep : List α × List α → Sum (List α × List α) (List α)
  | ([], done) => .inr done
  | (x :: xs, done) => .inl (xs, List.merge [x] done (fun a b => decide (a ≤ b)))

private theorem mergeSingleton_perm (x : α) (done : List α) :
    (List.merge [x] done (fun a b => decide (a ≤ b))).Perm (x :: done) :=
  List.merge_perm_append _

private theorem mergeSingleton_sorted (x : α) (done : List α)
    (hs : done.Pairwise (· ≤ ·)) :
    (List.merge [x] done (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
  simpa only [decide_eq_true_eq] using
    (List.sorted_merge (le := fun (x y : α) => decide (x ≤ y))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total) [x] done
      (by simp) (by simpa only [decide_eq_true_eq] using hs))

theorem insertionRun (pending done : List α) (hs : done.Pairwise (· ≤ ·)) :
    ∃ ys, run insertionStep (pending.length + 1) (pending, done) = some ys ∧
      SortingProblem (pending ++ done) ys := by
  induction pending generalizing done with
  | nil => exact ⟨done, rfl, List.Perm.refl _, hs⟩
  | cons x xs ih =>
    let next := List.merge [x] done (fun a b => decide (a ≤ b))
    obtain ⟨ys, hr, hp, hsort⟩ := ih next (mergeSingleton_sorted x done hs)
    refine ⟨ys, by exact hr, ?_, hsort⟩
    have hm := (List.Perm.refl xs).append (mergeSingleton_perm x done)
    exact hp.trans (hm.trans ((List.perm_middle (a := x) (l₁ := xs) (l₂ := done))))

theorem insertionStep_solves :
    SolvesWithSteps (@SortingProblem α _) (fun xs => (xs, ([] : List α))) insertionStep := by
  intro xs
  obtain ⟨ys, h, hs⟩ := insertionRun xs [] List.Pairwise.nil
  exact ⟨xs.length + 1, ys, h, by simpa only [List.append_nil] using hs⟩

end Sorting

example : sortValues ([31, 41, 59, 26, 41, 58] : List Nat) = [26, 31, 41, 41, 58, 59] := by
  simp [sortValues, List.mergeSort, List.merge]


end CLRS.Role
