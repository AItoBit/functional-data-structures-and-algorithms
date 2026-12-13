import SearchTrees.Catalan
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace CLRS.SearchTrees.Enumeration

open PowerSeries
open scoped PowerSeries

theorem positive_sqrt_unique (a b : ℚ⟦X⟧)
    (ac : constantCoeff ℚ a = 1) (bc : constantCoeff ℚ b = 1) (h : a^2 = b^2) : a = b := by
  have E : (a-b)*(a+b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp E with s | s
  · exact sub_eq_zero.mp s
  · have N := congrArg (constantCoeff ℚ) s
    rw [map_add, map_zero, ac, bc] at N
    norm_num at N

theorem binomial_series_one : binomialSeries ℚ (1:ℚ) = 1 + X := by
  ext n
  cases n with
  | zero =>
    simp [binomialSeries_coeff, Ring.choose_zero_right, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero => simp [binomialSeries_coeff, Ring.choose_one_right, coeff_one, coeff_X]
    | succ n =>
      have E : Ring.choose (1:ℚ) (n+1+1) = 0 := by
        rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      simp [binomialSeries_coeff,E,coeff_one,coeff_X]

/-- The selected square root is the nonintegral binomial expansion of
(1 - 4X)^(1/2), interpreted in rational formal power series. -/
theorem sqrtBranch_binomial :
    sqrtBranch = rescale (-4:ℚ) (binomialSeries ℚ (1/2:ℚ)) := by
  have S : ((binomialSeries ℚ (1/2:ℚ)) ^ 2) = 1 + X := by
    rw [pow_two, ← binomialSeries_add, show (1/2:ℚ)+(1/2)=1 by norm_num,binomial_series_one]
  refine positive_sqrt_unique _ _ sqrtBranch_constant ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, binomialSeries_coeff]
    simp [Ring.choose_zero_right]
  · rw [sqrtBranch_square, ← map_pow, S, map_add, map_one, rescale_X]
    have H : C ℚ (-4:ℚ) = (-4 : ℚ⟦X⟧) := by
      rw [map_neg]
      exact congrArg Neg.neg (map_natCast (C ℚ) 4)
    rw [H]
    ring

theorem count_binomial_expansion (n : ℕ) :
    (count n : ℚ) =
      -(Ring.choose (1/2:ℚ) (n+1) * (-4:ℚ)^(n+1)) / 2 := by
  have e := congrArg (coeff ℚ (n+1)) sqrtBranch_binomial
  rw [coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one] at e
  have left : coeff ℚ (n+1) sqrtBranch = -2 * (count n : ℚ) := by
    unfold sqrtBranch
    rw [map_sub, coeff_one]
    simp only [Nat.succ_ne_zero, if_false, zero_sub]
    rw [show (2 : ℚ⟦X⟧)*X*series = (X : ℚ⟦X⟧) * series * C ℚ 2 by rw [show C ℚ (2:ℚ) = 2 from map_natCast (C ℚ) 2]; ring,
      coeff_mul_C, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, series_coeff]
    ring
  rw [left] at e
  linear_combination -(1/2 : ℚ) * e

end CLRS.SearchTrees.Enumeration
