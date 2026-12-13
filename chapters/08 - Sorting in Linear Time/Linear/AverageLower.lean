import Linear.AverageMerge
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

namespace CLRS.Linear.Average
open Filter Asymptotics Real

/-- Subtracting the linear merge budget for fixed k leaves the sorting
lower bound. Instantiate with the worst-case work of a comparison sorter
obtained by k-sorting and then merging its k ordered lanes. -/
theorem lower_transfer (T : ℕ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (bound : ∀ᶠ n : ℕ in atTop,
      c * ((n:ℝ)*logb 2 n) ≤ T n + n * Nat.clog 2 k) :
    (fun n : ℕ => (n:ℝ)*logb 2 n) =O[atTop] T := by
  let C : ℝ := Nat.clog 2 k
  have logo : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound (2/c)
  filter_upwards [bound,logo.eventually_ge_atTop (2*C/c),eventually_ge_atTop 1] with n hn hl h1
  have z : 0 ≤ logb 2 (n:ℝ) := logb_nonneg (by norm_num) (by exact_mod_cast h1)
  have he : 2*C ≤ c * logb 2 (n:ℝ) := by
    have := (div_le_iff₀ hc).mp hl
    linarith
  have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  change c * ((n:ℝ)*logb 2 n) ≤ T n + n*C at hn
  have lo : c*((n:ℝ)*logb 2 n) ≤ 2*T n := by linarith
  have t : 0 ≤ T n := by linarith [mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg n) z)]
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) z), Real.norm_of_nonneg t]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by linarith)

theorem lane_log_bound {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    (Nat.clog 2 ((n+k-1)/k):ℝ) ≤ 3 * logb 2 ((n:ℝ)/k) := by
  let m := (n+k-1)/k
  let x := (n:ℝ)/k
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hx : 2 ≤ x := (le_div_iff₀ hp).mpr (by exact_mod_cast hn)
  have hl : 1 ≤ logb 2 x := by
    simpa [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using
      logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ)<2) hx
  by_cases hm : m ≤ 1
  · change (Nat.clog 2 m:ℝ) ≤ _
    rw [Nat.clog_of_right_le_one hm, Nat.cast_zero]
    linarith
  have H := Nat.div_mul_le_self (n+k-1) k
  have HC : m*k ≤ n+k := by unfold m; omega
  have H' : (m:ℝ) ≤ x+1 := by
    have h : (m:ℝ)*k ≤ (n:ℝ)+k := by exact_mod_cast HC
    have u : (m:ℝ) ≤ ((n:ℝ)+k)/k := (le_div_iff₀ hp).mpr h
    exact u.trans_eq (by
      show ((n:ℝ)+k)/k = x+1
      unfold x
      rw [add_div,div_self hp.ne'])
  have km : (2:ℝ)^(Nat.clog 2 m).pred ≤ m := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < m)).le
  have lt := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity)
    (km.trans (H'.trans (show x+1 ≤ 2*x by linarith)))
  have hx0 : 0 < x := by linarith
  rw [logb_pow,logb_mul (by norm_num) hx0.ne',logb_self_eq_one (by norm_num),mul_one] at lt
  have hc : (Nat.clog 2 m:ℝ) = ((Nat.clog 2 m).pred:ℝ)+1 := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ m))).symm
  change (Nat.clog 2 m:ℝ) ≤ 3 * logb 2 x
  linarith

theorem lane_sort_comparisons {α : Type*} [LinearOrder α] {n k : ℕ}
    (hk : 0 < k) (hn : 2*k ≤ n) (A : Fin n → α) :
    (laneCost hk A:ℝ) ≤ 3 * ((n:ℝ) * logb 2 ((n:ℝ)/k)) := by
  have p := laneCost_bound hk A
  have q : (laneCost hk A:ℝ) ≤ (n:ℝ) * Nat.clog 2 ((n+k-1)/k) := by exact_mod_cast p
  have H := mul_le_mul_of_nonneg_left (lane_log_bound hk hn) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

end CLRS.Linear.Average
