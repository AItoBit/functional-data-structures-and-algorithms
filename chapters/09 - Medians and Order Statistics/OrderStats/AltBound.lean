import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The sum of worst child sizes bounds all target ranks simultaneously. -/
namespace CLRS.OrderStats.Alt
open Finset

def spanSum (n : ℕ) : ℕ := ∑ j ∈ range n, max j (n-1-j)

theorem spanSum_two_more (n : ℕ) : spanSum (n+2) = spanSum n + 3*n+2 := by
  unfold spanSum
  rw [sum_range_succ, sum_range_succ']
  have aux (j : ℕ) (hj : j ∈ range n) :
      max (j+1) (n+2-1-(j+1)) = max j (n-1-j)+1 := by
    have := mem_range.mp hj
    rw [show n+2-1-(j+1) = (n-1-j)+1 by omega, max_add_add_right]
  rw [sum_congr rfl aux, sum_add_distrib]
  simp
  omega

theorem spanSum_bound (n : ℕ) : 4*spanSum n ≤ 3*n*n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [spanSum]
  | one => simp [spanSum]
  | more n ih _ =>
    rw [spanSum_two_more]
    nlinarith

/-- A deterministic rank transition for each pivot index. -/
def nextSize (n k j : ℕ) : ℕ :=
  if k < j then j else if j < k then n-1-j else 0

def nextRank (k j : ℕ) : ℕ := if k < j then k else k-(j+1)

theorem next_bound (n k j : ℕ) : nextSize n k j ≤ max j (n-1-j) := by
  unfold nextSize
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact Nat.zero_le _

/-- In a uniform fresh-pivot recurrence with scan toll n−1, the mean is
bounded by four comparisons per input key for every target rank. -/
theorem linear_of_recurrence (E : ℕ → ℕ → ℝ)
    (base : ∀ k, E 0 k = 0)
    (recurrence : ∀ n k, 0 < n → k < n →
      E n k = (n:ℝ)-1 + (∑ j ∈ range n, E (nextSize n k j) (nextRank k j)) / n)
    (n k : ℕ) (valid : k < n ∨ n = 0) : E n k ≤ 4*n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,base]
    have hk : k < n := valid.resolve_right hn
    have hp : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    rw [recurrence n k (by omega) hk]
    have le : (∑ j ∈ range n, E (nextSize n k j) (nextRank k j)) ≤ 3*(n:ℝ)*n := by
      calc
        _ ≤ ∑ j ∈ range n, 4*((max j (n-1-j):ℕ):ℝ) := by
          apply sum_le_sum
          intro j hj
          have jn := mem_range.mp hj
          have small : nextSize n k j < n := by
            unfold nextSize
            split_ifs <;> omega
          have rank : nextRank k j < nextSize n k j ∨ nextSize n k j = 0 := by
            unfold nextSize nextRank
            split_ifs <;> omega
          exact (ih _ small _ rank).trans (mul_le_mul_of_nonneg_left
            (show ((nextSize n k j):ℝ) ≤ ((max j (n-1-j):ℕ):ℝ) by exact_mod_cast next_bound n k j) (by norm_num))
        _ ≤ _ := by
          rw [← mul_sum, ← Nat.cast_sum]
          exact_mod_cast spanSum_bound n
    have u : (∑ j ∈ range n, E (nextSize n k j) (nextRank k j)) / n ≤ 3*n := by
      exact (div_le_iff₀ hp).mpr le
    linarith

end CLRS.OrderStats.Alt
