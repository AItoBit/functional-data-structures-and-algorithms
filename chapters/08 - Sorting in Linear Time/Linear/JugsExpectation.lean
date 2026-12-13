import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! # The uniform pivot-rank comparison budget -/
namespace CLRS.Linear.Jugs
open Finset Filter Real Asymptotics
noncomputable section

def harmonic (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i:ℝ)+1)
def budget (n : ℕ) : ℝ := 4*((n:ℝ)+1)*harmonic n - 7*n

theorem harmonic_succ (n : ℕ) : harmonic (n+1) = harmonic n + 1 / ((n:ℝ)+1) := by
  exact sum_range_succ _ _

theorem budget_zero : budget 0 = 0 := by simp [budget,harmonic]

theorem budget_weighted (n : ℕ) :
    (n:ℝ)*budget n = 2*(∑ i ∈ range n, budget i) + n*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have e : budget (n+1) = budget n + 4*harmonic n + 4*((n:ℝ)+2)/((n:ℝ)+1) - 7 := by
      unfold budget
      rw [harmonic_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [e]
    have h : ((n:ℝ)+1) * (4*((n:ℝ)+2)/((n:ℝ)+1)) = 4*((n:ℝ)+2) := by
      field_simp
    nlinarith [show budget n = 4*((n:ℝ)+1)*harmonic n - 7*n from rfl]

theorem budget_step {n : ℕ} (h : 0 < n) :
    budget n = 2/(n:ℝ)*(∑ i ∈ range n, budget i) + (2*n-1) := by
  have E := budget_weighted n
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  calc
    _ = _ := E
    _ = _ := by field_simp; ring

theorem harmonic_bounds (n : ℕ) :
    log ((n:ℝ)+1) ≤ harmonic n ∧ harmonic n ≤ 1 + log n := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ,Nat.cast_succ]
    have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
    have H := log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+2)/(n+1) by positivity)
    rw [log_div (by positivity) hp.ne'] at H
    have e : ((n:ℝ)+2)/(n+1)-1 = 1/(n+1) := by field_simp; ring
    rw [e] at H
    constructor
    · convert (show log ((n:ℝ)+2) ≤ harmonic n + 1/(n+1) by linarith [ih.1]) using 2; ring
    · cases n with
      | zero => simp [harmonic]
      | succ n =>
        have hn : (0:ℝ) < (↑(n+1):ℝ) := by positivity
        have H' := log_le_sub_one_of_pos (show (0:ℝ) < (↑(n+1):ℝ)/(↑(n+1)+1) by positivity)
        rw [log_div hn.ne' (by positivity)] at H'
        have e' : (↑(n+1):ℝ)/(↑(n+1)+1)-1 = -(1/(↑(n+1)+1)) := by field_simp
        rw [e'] at H'
        linarith [ih.2]

theorem budget_upper (n : ℕ) (hn : 2 ≤ n) :
    budget n ≤ 6*(n:ℝ)*(1+log n) := by
  have N : (2:ℝ) ≤ n := by exact_mod_cast hn
  have l := log_nonneg (show (1:ℝ) ≤ n by linarith)
  have H := mul_le_mul_of_nonneg_left (harmonic_bounds n).2
    (show 0 ≤ 4*((n:ℝ)+1) by positivity)
  unfold budget
  nlinarith [mul_nonneg (show (0:ℝ) ≤ n-2 by linarith) l]

theorem budget_log_upper : budget =O[atTop] (fun n : ℕ => (n:ℝ)*log n) := by
  have logtop : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 12
  filter_upwards [eventually_ge_atTop 2, logtop.eventually_ge_atTop 4] with n hn hl
  have H := budget_upper n hn
  have Hp := mul_le_mul_of_nonneg_left (harmonic_bounds n).1
    (show 0 ≤ 4*((n:ℝ)+1) by positivity)
  have l := log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  have h₄ : (4:ℝ) ≤ log ((n:ℝ)+1) := hl.trans l
  have z : 0 ≤ budget n := by
    unfold budget
    nlinarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*((n:ℝ)+1) by positivity)]
  rw [Real.norm_of_nonneg z,Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  nlinarith [mul_le_mul_of_nonneg_left (show 1+log n ≤ 2*log n by linarith) (show 0 ≤ 6*(n:ℝ) by positivity)]

end
end CLRS.Linear.Jugs
