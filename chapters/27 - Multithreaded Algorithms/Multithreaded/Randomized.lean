import Multithreaded.Dynamics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace CLRS.Multithreaded.Randomized

def expect {Ω : Type} (outcomes : Finset Ω) (mass time : Ω → ℚ) : ℚ :=
  ∑ w ∈ outcomes, mass w * time w

theorem expected_laws {Ω : Type} (outcomes : Finset Ω) (mass work span time : Ω → ℚ)
    (p : ℚ) (weights : ∀ w ∈ outcomes, 0 ≤ mass w)
    (workLaw : ∀ w ∈ outcomes, work w ≤ p * time w)
    (spanLaw : ∀ w ∈ outcomes, span w ≤ time w)
    (greedyLaw : ∀ w ∈ outcomes, p * time w ≤ work w + (p-1)*span w) :
    expect outcomes mass work ≤ p * expect outcomes mass time ∧
    expect outcomes mass span ≤ expect outcomes mass time ∧
    p * expect outcomes mass time ≤ expect outcomes mass work + (p-1)*expect outcomes mass span := by
  unfold expect
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum ?_, Finset.sum_le_sum ?_, Finset.sum_le_sum ?_⟩
  · intro w hw
    simpa only [mul_left_comm p] using mul_le_mul_of_nonneg_left (workLaw w hw) (weights w hw)
  · intro w hw
    exact mul_le_mul_of_nonneg_left (spanLaw w hw) (weights w hw)
  · intro w hw
    simpa only [mul_left_comm p, mul_left_comm (p-1), mul_add] using
      mul_le_mul_of_nonneg_left (greedyLaw w hw) (weights w hw)

theorem speedup_example :
    ((1/100 : ℚ)*10000 + (99/100)*10^9) / ((1/100)*1 + (99/100)*10^9) < 2 ∧
    (1/100 : ℚ)*(10000/1) + (99/100)*(10^9 / 10^9) = 10099/100 := by norm_num

end CLRS.Multithreaded.Randomized
