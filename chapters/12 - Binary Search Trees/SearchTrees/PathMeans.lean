import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CLRS.SearchTrees.PathMeans

open Finset
open scoped BigOperators

/-- The expected path length after choosing the root rank uniformly and
recursively building the two sides. The expression is multiplied by the number
of possible root ranks. -/
def RootLaw (P : ℕ → ℝ) : Prop :=
  P 0 = 0 ∧ ∀ n : ℕ,
    ((n : ℝ) + 1) * P (n + 1) =
      ∑ i ∈ range (n+1), (P i + P (n-i) + (n : ℝ))

theorem double_sum {P : ℕ → ℝ} (h : RootLaw P) (n : ℕ) :
    ((n : ℝ) + 1) * P (n+1) =
      2 * (∑ i ∈ range (n+1), P i) + ((n : ℝ)+1) * n := by
  rw [h.2, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have reverse_sum := sum_range_reflect P (n+1)
  simp only [Nat.add_sub_cancel] at reverse_sum
  rw [reverse_sum, Nat.cast_add, Nat.cast_one]
  ring

theorem advance {P : ℕ → ℝ} (h : RootLaw P) (n : ℕ) :
    ((n : ℝ)+1) * P (n+1) = ((n : ℝ)+2) * P n + 2*n := by
  cases n with
  | zero =>
    have e := double_sum h 0
    simpa [h.1] using e
  | succ n =>
    have e := double_sum h (n+1)
    have f := double_sum h n
    rw [sum_range_succ (f := P)] at e
    push_cast at e ⊢
    linarith only [e,f]

noncomputable def H : ℕ → ℝ
  | 0 => 0
  | n+1 => H n + ((n : ℝ)+1)⁻¹

theorem path_mean_exact {P : ℕ → ℝ} (h : RootLaw P) (n : ℕ) :
    P n = 2*((n : ℝ)+1)*H n - 4*n := by
  induction n with
  | zero => simp [h.1, H]
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply (mul_left_cancel₀ hn.ne')
    rw [advance h, ih, H, Nat.cast_succ]
    field_simp [hn.ne']; ring

theorem logarithm_step {x : ℝ} (hx : 0 < x) :
    (x+1)⁻¹ ≤ Real.log (x+1) - Real.log x := by
  have hp : 0 < x+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have e : x / (x+1) - 1 = -(x+1)⁻¹ := by field_simp [hp.ne']
  linarith only [e,h]

theorem harmonic_upper (n : ℕ) : H n ≤ 1 + Real.log n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    cases n with
    | zero => simp [H]
    | succ n =>
      have h := logarithm_step (x := ((n+1 : ℕ) : ℝ)) (by positivity)
      rw [H, Nat.cast_succ]
      push_cast at h ih ⊢
      linarith

theorem path_mean_upper {P : ℕ → ℝ} (h : RootLaw P) (n : ℕ) :
    P n ≤ 2*((n : ℝ)+1)*(1 + Real.log n) - 4*n := by
  rw [path_mean_exact h]
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_left (harmonic_upper n) (by positivity)

theorem mean_depth_upper {P : ℕ → ℝ} (h : RootLaw P) (n : ℕ) (hn : 0 < n) :
    P n / n ≤ 4 * (1 + Real.log n) := by
  have hnat : 1 ≤ n := hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hone : 1 ≤ (n : ℝ) := by exact_mod_cast hnat
  have logpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hone
  apply (div_le_iff₀ hn').mpr
  have e := path_mean_upper h n
  have f := mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith) logpos
  nlinarith only [e,f,hone]

end CLRS.SearchTrees.PathMeans
