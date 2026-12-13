import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! CLRS Chapter 2, §§2.1–2.2: loop invariants and cost models. -/

namespace CLRS.GettingStarted

/-- Initialization at the empty processed and maintenance at each step imply
the invariant at termination. -/
theorem finiteLoop_invariant {Action State : Type*}
    (step : State → Action → State) (P : List Action → State → Prop)
    (maintain : ∀ processed state action, P processed state → P (processed ++ [action]) (step state action))
    (processed remaining : List Action) (state : State) (h : P processed state) :
    P (processed ++ remaining) (remaining.foldl step state) := by
  induction remaining generalizing processed state with
  | nil => simpa
  | cons a remaining ih =>
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using
      ih (processed ++ [a]) (step state a) (maintain processed state a h)

/-- The primitive operation categories used for a weighted RAM trace. -/
inductive RamOperation where
  | arithmetic
  | movement
  | control
  deriving DecidableEq, Repr

def traceCost (charge : RamOperation → Nat) (trace : List RamOperation) : Nat :=
  (trace.map charge).sum

theorem traceCost_append (charge : RamOperation → Nat) (left right : List RamOperation) :
    traceCost charge (left ++ right) = traceCost charge left + traceCost charge right := by
  induction left with
  | nil => simp [traceCost]
  | cons op left ih =>
    simp only [traceCost, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem traceCost_unit (trace : List RamOperation) :
    traceCost (fun _ => 1) trace = trace.length := by
  induction trace with
  | nil => rfl
  | cons op xs ih =>
    simp only [traceCost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Explicit positive constant-factor bounds for natural input sizes. -/
def ThetaNat (f g : Nat → ℝ) : Prop :=
  ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
    ∃ threshold : Nat, ∀ n ≥ threshold, lower * g n ≤ f n ∧ f n ≤ upper * g n

/-- Exercise 2.2-1. The cubic term controls the order of growth. -/
noncomputable def exerciseCubic (n : Nat) : ℝ :=
  (n : ℝ) ^ 3 / 1000 - 100 * (n : ℝ) ^ 2 - 100 * (n : ℝ) + 3

theorem exerciseCubic_theta : ThetaNat exerciseCubic (fun n => (n : ℝ) ^ 3) := by
  refine ⟨1 / 2000, 1 / 1000, by norm_num, by norm_num, 400000, ?_⟩
  intro n hn
  have hnR : (400000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ n by linarith)
      (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)]
  have hsquare : 100 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 4000 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnR) (sq_nonneg (n : ℝ))]
  have hlinear : 100 * (n : ℝ) ≤ (n : ℝ) ^ 3 / 4000 :=
    (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 100)).trans hsquare
  unfold exerciseCubic
  constructor
  · linarith only [hsquare, hlinear]
  · linarith only [hnR, sq_nonneg (n : ℝ)]

end CLRS.GettingStarted
