import Quick.FuzzyCost
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CLRS.Quick.Fuzzy
open Finset
noncomputable section

def H (n : ℕ) : ℝ := ∑ j ∈ range n, ((j:ℝ)+1)⁻¹
def budget (n : ℕ) : ℝ := 2*((n:ℝ)+1)*H n

@[simp] theorem H_zero : H 0 = 0 := by simp [H]
theorem H_succ (n : ℕ) : H (n+1) = H n + ((n:ℝ)+1)⁻¹ := sum_range_succ _ _
theorem H_nonneg (n : ℕ) : 0 ≤ H n := sum_nonneg fun _ _ => by positivity

theorem H_bounds (n : ℕ) : Real.log ((n:ℝ)+1) ≤ H n ∧ H n ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [H_succ,Nat.cast_succ]
    constructor
    · have h := Real.log_le_sub_one_of_pos
        (by positivity : 0 < ((n:ℝ)+1+1) / (n+1))
      rw [Real.log_div (by positivity) (by positivity),
        add_div, div_self (by positivity : (n:ℝ)+1 ≠ 0), one_div] at h
      linarith [ih.1]
    · by_cases hb : n = 0
      · simp [hb]
      have h := Real.log_le_sub_one_of_pos
        (by positivity : 0 < (n:ℝ) / (n+1))
      rw [Real.log_div (by positivity) (by positivity),
        show (n:ℝ)/(n+1) = 1 - ((n:ℝ)+1)⁻¹ by field_simp] at h
      linarith [ih.2]

theorem budget_mono : Monotone budget := by
  apply monotone_nat_of_le_succ
  intro n
  unfold budget
  rw [H_succ,Nat.cast_add,Nat.cast_one]
  have h := H_nonneg n
  nlinarith [inv_nonneg.mpr (show (0:ℝ) ≤ n+1 by positivity),
    mul_nonneg (show (0:ℝ) ≤ n by positivity)
      (inv_nonneg.mpr (show (0:ℝ) ≤ n+1 by positivity))]

theorem budget_eq (n : ℕ) :
    (n:ℝ)*budget n = n*n + 2*(∑ i ∈ range n,budget i) + 3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have step : ((n:ℝ)+1)*budget (n+1) = ((n:ℝ)+2)*budget n + 2*((n:ℝ)+2) := by
      unfold budget
      rw [H_succ,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    rw [step]
    linarith

theorem rank_budget_sum (n : ℕ) :
    (∑ j : Fin n, (budget j.val + budget j.rev.val)) = 2 * ∑ i ∈ range n,budget i := by
  rw [sum_add_distrib, show (∑ j : Fin n, budget j.rev.val) = ∑ j : Fin n, budget j.val
    from Equiv.sum_comp Fin.revPerm (fun j : Fin n => budget j.val), Fin.sum_univ_eq_sum_range]
  ring

variable {α : Type*} [LinearOrder α]

theorem expected_bound (xs : List (Interval α)) :
    expected xs ≤ budget xs.length := by
  classical
  by_cases hn : xs.length = 0
  · rw [expected.eq_def,dif_pos hn,hn]
    simp [budget]
  have npos : (0:ℝ) < xs.length := by positivity
  obtain ⟨e,hs⟩ := rank_sizes xs
  rw [expected.eq_def,dif_neg hn]
  rw [← Equiv.sum_comp e (fun i => expected (left (pivot (xs.get i) xs) xs) +
      expected (right (pivot (xs.get i) xs) xs))]
  have hh : (∑ j : Fin xs.length,
      (expected (left (pivot (xs.get (e j)) xs) xs) +
      expected (right (pivot (xs.get (e j)) xs) xs))) ≤
      2 * ∑ i ∈ range xs.length,budget i := by
    rw [← rank_budget_sum]
    apply sum_le_sum
    intro j _
    exact add_le_add
      ((expected_bound _).trans (budget_mono (hs j).1))
      ((expected_bound _).trans (budget_mono (hs j).2))
  apply le_trans (add_le_add_left (div_le_div_of_nonneg_right hh npos.le) _)
  rw [← sub_nonneg]
  have hb := budget_eq xs.length
  have E : (budget xs.length - ((xs.length:ℝ) +
    2 * (∑ i ∈ range xs.length,budget i) / xs.length)) = 3 := by
    field_simp [npos.ne']
    linarith
  rw [E]
  norm_num
termination_by xs.length
decreasing_by
  · exact (smaller (List.get_mem xs (e j))).1
  · exact (smaller (List.get_mem xs (e j))).2

theorem expected_log_bound (xs : List (Interval α)) :
    expected xs ≤ 2*((xs.length:ℝ)+1)*(1+Real.log xs.length) :=
  (expected_bound xs).trans (mul_le_mul_of_nonneg_left (H_bounds xs.length).2 (by positivity))

end
end CLRS.Quick.Fuzzy
