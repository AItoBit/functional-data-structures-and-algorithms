import Mathlib.Data.Real.GoldenRatio
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Problem 4-4. Fibonacci numbers by generating functions

All series are formal over the reals. Each denominator is a unit with
an explicit inverse, so no analytic convergence hypothesis is needed.
The coefficient formula is obtained from partial fractions.
-/

open Real goldenRatio PowerSeries
noncomputable section
namespace CLRS.Divide.Generating

def F : ℝ⟦X⟧ := PowerSeries.mk fun i => (Nat.fib i : ℝ)

theorem coeff_F (i : ℕ) : coeff ℝ i F = Nat.fib i := coeff_mk _ _

/-- Part (a). The constant and linear terms supply the two initial values. -/
theorem recurrence : F = X + X * F + X^2 * F := by
  apply PowerSeries.ext
  intro i
  rw [sq, mul_assoc, map_add, map_add, coeff_F]
  match i with
  | 0 => simp [coeff_zero_X_mul]
  | 1 => simp [coeff_succ_X_mul, coeff_F, coeff_zero_X_mul]
  | n+2 =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_F, coeff_F,
      coeff_X, if_neg (by omega), Nat.fib_add_two, Nat.cast_add]
    ring

/-- The nth coefficient of the formal geometric series is r^n. -/
def geometric (r : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n => r^n

theorem geometric_inverse (r : ℝ) : (1 - C ℝ r * X) * geometric r = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_C_mul]
  cases n with
  | zero => simp [geometric, coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, geometric, coeff_mk, coeff_mk, coeff_one, if_neg (by omega),
      pow_succ', sub_self]

/-- The formal reciprocal of 1 − rX is exhibited as part of the unit. -/
def factor (r : ℝ) : ℝ⟦X⟧ˣ :=
  ⟨1 - C ℝ r * X, geometric r, geometric_inverse r, by rw [mul_comm, geometric_inverse]⟩

def denominator := factor φ * factor ψ

theorem factorization : (denominator : ℝ⟦X⟧) = 1 - X - X ^ 2 := by
  change (1 - C ℝ φ * X) * (1 - C ℝ ψ * X) = _
  calc
    _ = 1 - C ℝ (φ + ψ) * X + C ℝ (φ * ψ) * X^2 := by rw [map_add, map_mul]; ring
    _ = _ := by rw [gold_add_goldConj, gold_mul_goldConj, map_one, map_neg, map_one]; ring

/-- Part (b). Cross-multiplication uses precisely the equation from part (a). -/
theorem cross_multiply : F * (1 - X - X ^ 2) = X := by
  calc
    _ = F - X * F - X ^ 2 * F := by ring
    _ = X := by
      conv_lhs => lhs; lhs; rw [recurrence]
      ring

theorem rational_form : F = X * (↑(denominator⁻¹) : ℝ⟦X⟧) := by
  apply (Units.eq_mul_inv_iff_mul_eq denominator).mpr
  rw [factorization, cross_multiply]

theorem reciprocal_split :
    X * (↑(denominator⁻¹) : ℝ⟦X⟧) =
      C ℝ (1 / √5) * ((↑((factor φ)⁻¹) : ℝ⟦X⟧) - (↑((factor ψ)⁻¹) : ℝ⟦X⟧)) := by
  symm
  apply (Units.eq_mul_inv_iff_mul_eq denominator).mpr
  rw [denominator, Units.val_mul, mul_assoc, sub_mul]
  have cancel (r s : ℝ) :
      (↑((factor r)⁻¹) : ℝ⟦X⟧) * (↑(factor r) * (↑(factor s) : ℝ⟦X⟧)) = (↑(factor s) : ℝ⟦X⟧) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [cancel, mul_comm (↑(factor φ) : ℝ⟦X⟧) (↑(factor ψ) : ℝ⟦X⟧), cancel]
  change C ℝ (1 / √5) * ((1 - C ℝ ψ * X) - (1 - C ℝ φ * X)) = X
  calc
    _ = C ℝ (1 / √5 * (φ - ψ)) * X := by rw [map_mul, map_sub]; ring
    _ = X := by
      rw [gold_sub_goldConj, div_mul_cancel₀ _ (by positivity), map_one, one_mul]

theorem partial_fractions :
    F = C ℝ (1 / √5) * (geometric φ - geometric ψ) :=
  rational_form.trans reciprocal_split

/-- Part (c). Equality of the series gives the exact coefficients. -/
theorem binet (n : ℕ) : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / √5 := by
  rw [← coeff_F, partial_fractions, coeff_C_mul, map_sub, geometric, geometric, coeff_mk, coeff_mk]
  ring

theorem series_expansion :
    F = PowerSeries.mk (fun n => (φ ^ n - ψ ^ n) / √5) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_F, coeff_mk, binet]

/-- Part (d). The scaled conjugate contributes less than half a unit,
including at index zero where the unscaled absolute power is one. -/
theorem rounding_error (n : ℕ) : |φ ^ n / √5 - (Nat.fib n : ℝ)| < 1 / 2 := by
  have hs : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hc : |ψ| ≤ 1 := abs_le.mpr ⟨neg_one_lt_goldConj.le, goldConj_neg.le.trans zero_le_one⟩
  rw [binet, ← sub_div, sub_sub_cancel, abs_div, abs_pow,
    abs_of_pos (show 0 < √5 by positivity), div_lt_iff₀ (by positivity)]
  linarith [pow_le_one₀ (n := n) (abs_nonneg ψ) hc]

theorem nearest_integer (n : ℕ) :
    (Nat.fib n : ℤ) = ⌊φ ^ n / √5 + 1 / 2⌋ := by
  rw [eq_comm, Int.floor_eq_iff, Int.cast_natCast]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (rounding_error n)
  constructor <;> linarith

end CLRS.Divide.Generating
