import Mathlib.Data.Real.GoldenRatio
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecificLimits.Basic

/-! CLRS §3.2. The Fibonacci recurrence, closed form and rounding formula. -/

open Filter Asymptotics Real goldenRatio

namespace CLRS.Growth
noncomputable section

/-- Equation (3.22). -/
theorem fibonacci_recurrence :
    Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧
    ∀ i, Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i :=
  ⟨Nat.fib_zero, Nat.fib_one, fun _ => Nat.fib_add_two.trans (add_comm _ _)⟩

/-- Equations (3.23) and (3.24), Exercise 3.2-6. -/
theorem golden_roots :
    φ = (1 + √5) / 2 ∧ ψ = (1 - √5) / 2 ∧ φ ^ 2 = φ + 1 ∧ ψ ^ 2 = ψ + 1 :=
  ⟨rfl, rfl, gold_sq, goldConj_sq⟩

theorem golden_roots_complete (x : ℝ) : x ^ 2 = x + 1 ↔ x = φ ∨ x = ψ := by
  have fac : (x - φ) * (x - ψ) = x ^ 2 - (x + 1) := by
    linear_combination -x * gold_add_goldConj + gold_mul_goldConj
  rw [← sub_eq_zero, ← fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exercise 3.2-7. The induction simultaneously uses two adjacent indices. -/
theorem fibonacci_closed_form (i : ℕ) :
    (Nat.fib i : ℝ) = (φ ^ i - ψ ^ i) / √5 := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp [div_self (show √5 ≠ 0 by positivity)]
  | more n hn hs =>
    rw [Nat.fib_add_two, Nat.cast_add, hn, hs, pow_add φ n 2, pow_add ψ n 2, gold_sq, goldConj_sq]
    ring

/-- At index zero the conjugate's absolute power is exactly one.
The scaled error is still strictly less than one half. -/
theorem fibonacci_error (i : ℕ) :
    |φ ^ i / √5 - (Nat.fib i : ℝ)| < 1 / 2 := by
  have hs : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hc : |ψ| ≤ 1 := abs_le.mpr ⟨neg_one_lt_goldConj.le, goldConj_neg.le.trans zero_le_one⟩
  rw [fibonacci_closed_form, ← sub_div, sub_sub_cancel, abs_div, abs_pow,
    abs_of_pos (show 0 < √5 by positivity), div_lt_iff₀ (by positivity)]
  linarith [pow_le_one₀ (n := i) (abs_nonneg ψ) hc]

/-- Equation (3.25). -/
theorem fibonacci_nearest (i : ℕ) :
    (Nat.fib i : ℤ) = ⌊φ ^ i / √5 + 1 / 2⌋ := by
  rw [eq_comm, Int.floor_eq_iff, Int.cast_natCast]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (fibonacci_error i)
  constructor <;> linarith

/-- The order of growth is exponential in the index. -/
theorem fibonacci_exponential :
    (fun n : ℕ => (Nat.fib n : ℝ)) =Θ[atTop] (fun n : ℕ => φ ^ n) := by
  have high : ∀ᶠ n : ℕ in atTop, 3 ≤ φ ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_gold).eventually (eventually_ge_atTop 3)
  have h₁ : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : √5 < (3 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs : 0 < √5 := by positivity
  have approx : ∀ᶠ n : ℕ in atTop,
      (Nat.fib n : ℝ) ≤ φ ^ n ∧ φ ^ n ≤ 6 * (Nat.fib n : ℝ) := by
    filter_upwards [high] with n hn
    obtain ⟨hl, hu⟩ := abs_lt.mp (fibonacci_error n)
    have h₃ : φ ^ n / √5 ≤ φ ^ n / 2 :=
      div_le_div_of_nonneg_left (by linarith) zero_lt_two h₁.le
    have h₄ : φ ^ n / 3 ≤ φ ^ n / √5 :=
      div_le_div_of_nonneg_left (by linarith) hs h₂.le
    constructor <;> linarith
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [approx] with n h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg gold_pos.le n),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.fib n)), one_mul] using h.1
  · refine IsBigO.of_bound 6 ?_
    filter_upwards [approx] with n h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg gold_pos.le n),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.fib n)), one_mul] using h.2

end
end CLRS.Growth
