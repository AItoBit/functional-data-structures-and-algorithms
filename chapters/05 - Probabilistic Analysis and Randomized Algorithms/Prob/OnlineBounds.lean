import Prob.OnlineLaw
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The on-line hiring cutoff

Logarithms telescope to give both integral comparisons in the text.
Splitting off the first term yields a stronger lower bound that survives
rounding the continuous optimizer down to an integer.
-/

namespace CLRS.Prob.Online
noncomputable section
open Real Filter Finset
open scoped Topology
variable {k n : ℕ}

theorem harmonic_lower (hk : 0 < k) (h : k ≤ n) :
    log n - log k ≤ ∑ j ∈ Ico k n, 1 / (j:ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h, Nat.cast_add, Nat.cast_one]
    have hn : (0:ℝ) < n := by exact_mod_cast hk.trans_le h
    have e := log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/(n:ℝ) by positivity)
    rw [log_div (by positivity) hn.ne',add_div,div_self hn.ne'] at e
    linarith

theorem harmonic_upper (hk : 1 < k) (h : k ≤ n) :
    (∑ j ∈ Ico k n, 1 / (j:ℝ)) ≤ log (n-1 : ℝ) - log (k-1 : ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hp : (1:ℝ) < n := by exact_mod_cast hk.trans_le h
    have hn : (0:ℝ) < n := by linarith
    have e := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp) hn)
    rw [log_div (by linarith) hn.ne', sub_div, div_self hn.ne'] at e
    linarith

def lower (n x : ℝ) := x/n * (log n - log x)

theorem probability_lower [NeZero n] (hk : 0 < k) (h : k < n) :
    lower n k ≤ probability n k := by
  rw [probability_eq hk h]
  exact mul_le_mul_of_nonneg_left (harmonic_lower hk h.le) (by positivity)

theorem probability_upper [NeZero n] (hk : 1 < k) (h : k < n) :
    probability n k ≤ k / (n:ℝ) * (log (n-1:ℝ) - log (k-1:ℝ)) := by
  rw [probability_eq (by omega) h]
  exact mul_le_mul_of_nonneg_left (harmonic_upper hk h.le) (by positivity)

theorem lower_derivative {N x : ℝ} (hx : 0 < x) :
    HasDerivAt (lower N) ((log N - log x - 1) / N) x := by
  have h := ((hasDerivAt_id' x).div_const N).mul ((hasDerivAt_log hx.ne').const_sub (log N))
  convert h using 1
  rw [mul_neg,div_mul_eq_mul_div x N,mul_inv_cancel₀ hx.ne']
  ring

theorem critical_iff {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    deriv (lower N) x = 0 ↔ x = N / exp 1 := by
  rw [(lower_derivative hx).deriv,div_eq_zero_iff, or_iff_left hN.ne',
    sub_eq_zero]
  have e : log N - log (exp 1) = log (N / exp 1) := (log_div hN.ne' (exp_pos 1).ne').symm
  rw [log_exp] at e
  constructor
  · intro h
    apply (strictMonoOn_log).injOn (show x ∈ Set.Ioi (0:ℝ) from hx)
      (show N / exp 1 ∈ Set.Ioi (0:ℝ) from by exact div_pos hN (exp_pos 1))
    linarith
  · intro h
    rw [h]
    linarith

theorem lower_peak {N : ℝ} (hN : 0 < N) : lower N (N / exp 1) = 1 / exp 1 := by
  rw [lower, log_div hN.ne' (exp_pos 1).ne', log_exp]
  field_simp
  ring

theorem lower_max {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    lower N x ≤ 1 / exp 1 := by
  have e := log_le_sub_one_of_pos (div_pos (div_pos hN (exp_pos 1)) hx)
  rw [log_div (by positivity) hx.ne', log_div hN.ne' (exp_pos 1).ne', log_exp] at e
  have h := mul_le_mul_of_nonneg_left e hx.le
  rw [mul_sub x _ 1, mul_div_cancel₀ _ hx.ne'] at h
  rw [lower, div_mul_eq_mul_div, div_le_div_iff₀ hN (exp_pos 1)]
  have he := (le_div_iff₀ (exp_pos 1)).mp (show x * (log N - log x) ≤ N / exp 1 by linarith)
  simpa using he

def cutoff (n : ℕ) := ⌊(n:ℝ) / exp 1⌋₊

theorem cutoff_valid (hn : 3 ≤ n) : 0 < cutoff n ∧ cutoff n < n := by
  have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_one_lt_d9
  have h := one_lt_exp_iff.mpr (show (0:ℝ) < 1 by norm_num)
  rw [cutoff,Nat.floor_pos,Nat.floor_lt (by positivity)]
  exact ⟨(le_div_iff₀ (exp_pos 1)).mpr (by linarith),div_lt_self (by linarith) h⟩

/-- Rounding down does not cost even a finite-size error in the guarantee. -/
theorem floor_guarantee (hn : 3 ≤ n) : 1 / exp 1 ≤ formula n (cutoff n) := by
  let k := cutoff n
  obtain ⟨hk,hkn⟩ := cutoff_valid hn
  have hN : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  have hx : (0:ℝ) < k := by exact_mod_cast hk
  let x := (n:ℝ)/exp 1
  have hl : (k:ℝ) ≤ x := Nat.floor_le (by positivity)
  have hu : x < k+1 := Nat.lt_floor_add_one _
  have hx' := hx.trans_le hl
  have e := log_le_sub_one_of_pos (div_pos (show (0:ℝ)<k+1 by linarith) hx')
  rw [log_div (by positivity) hx'.ne'] at e
  have el : 0 ≤ log (k+1:ℝ) - log x := sub_nonneg.mpr (log_le_log hx' hu.le)
  have h1 := (mul_le_mul_of_nonneg_right hl el).trans (mul_le_mul_of_nonneg_left e hx'.le)
  rw [mul_sub x, mul_div_cancel₀ _ hx'.ne', mul_one] at h1
  have h2 : log x = log n - 1 := by rw [show x = _ from rfl,log_div hN.ne' (exp_pos 1).ne', log_exp]
  rw [h2] at h1
  have h3 := harmonic_lower (Nat.succ_pos k) (show k+1 ≤ n from hkn)
  rw [Nat.cast_succ] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hx.le
  change _ ≤ (k:ℝ) / n * ∑ j ∈ Ico k n, 1 / (j:ℝ)
  rw [sum_eq_sum_Ico_succ_bot (show k < n from hkn), div_mul_eq_mul_div,
    le_div_iff₀ hN, mul_add, mul_div_cancel₀ _ hx.ne', div_mul_eq_mul_div,one_mul]
  change x ≤ _
  linarith

theorem strategy_guarantee [NeZero n] (hn : 3 ≤ n) :
    1 / exp 1 ≤ probability n (cutoff n) := by
  obtain ⟨hk,hkn⟩ := cutoff_valid hn
  rw [probability_eq hk hkn]
  exact floor_guarantee hn

/-- At n = 2 only k = 1 is admissible. -/
theorem two : probability 2 1 = 1/2 ∧ 1 / exp 1 ≤ probability 2 1 := by
  rw [probability_eq (by decide) (by decide), formula, sum_eq_sum_Ico_succ_bot (by decide)]
  norm_num
  have he := exp_one_gt_d9
  rw [← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

/-- Upper bound for every allowed cutoff, including k = 1. -/
theorem uniform_upper (hk : 0 < k) (h : k < n) :
    formula n k ≤ 1 / exp 1 + 1 / n := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he := harmonic_upper (show 1 < k+1 by omega) (show k+1 ≤ n from h)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at he
  have hlog := log_le_log (sub_pos.mpr hn) (show (n-1:ℝ) ≤ n by linarith)
  have lt : (0:ℝ) < n := by linarith
  have ht := he.trans (sub_le_sub_right hlog _)
  rw [formula,sum_eq_sum_Ico_succ_bot h,mul_add]
  have hc : (k:ℝ)/n * (1/k) = 1/n := by field_simp; ring
  rw [hc, add_comm]
  exact add_le_add (le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) (lower_max lt hp)) le_rfl

/-- A finite-difference rule for comparing neighboring cutoffs. -/
theorem increment (hk : 0 < k) (h : k < n) :
    formula n (k+1) - formula n k = ((∑ j ∈ Ico (k+1) n, 1 / (j:ℝ)) - 1) / n := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hn : (0:ℝ) < n := by exact_mod_cast hk.trans h
  unfold formula
  rw [sum_eq_sum_Ico_succ_bot h, Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- The order on the exact probabilities determines a finite optimizer. -/
def optimum (n : ℕ) :=
  if h : 1 < n then
    ((Ico 1 n).exists_max_image (formula n) ⟨1,mem_Ico.mpr ⟨le_rfl,h⟩⟩).choose
  else 0

theorem optimum_spec (hn : 1 < n) :
    (0 < optimum n ∧ optimum n < n) ∧
      ∀ j, 0 < j → j < n → formula n j ≤ formula n (optimum n) := by
  rw [optimum,dif_pos hn]
  obtain ⟨hm,hmax⟩ :=
    ((Ico 1 n).exists_max_image (formula n) ⟨1,mem_Ico.mpr ⟨le_rfl,hn⟩⟩).choose_spec
  exact ⟨mem_Ico.mp hm, fun j hj hjn => hmax j (mem_Ico.mpr ⟨hj,hjn⟩)⟩

theorem regret_bound [NeZero n] (hn : 3 ≤ n) :
    0 ≤ probability n (optimum n) - probability n (cutoff n) ∧
    probability n (optimum n) - probability n (cutoff n) ≤ 1 / n := by
  obtain ⟨⟨ho,hon⟩,hm⟩ := optimum_spec (n:=n) (by omega)
  obtain ⟨hk,hkn⟩ := cutoff_valid hn
  rw [probability_eq ho hon,probability_eq hk hkn]
  exact ⟨sub_nonneg.mpr (hm _ hk hkn), by linarith [uniform_upper ho hon,floor_guarantee hn]⟩

theorem cutoff_limit :
    Tendsto (fun n => formula n (cutoff n)) atTop (𝓝 (1 / exp 1)) := by
  have h : Tendsto (fun n : ℕ => 1 / exp 1 + 1 / (n:ℝ)) atTop (𝓝 (1 / exp 1)) := by
    simpa using (tendsto_const_nhds (x:=1/exp 1)).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn using floor_guarantee hn
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact uniform_upper (cutoff_valid hn).1 (cutoff_valid hn).2

theorem optimum_limit :
    Tendsto (fun n => formula n (optimum n)) atTop (𝓝 (1 / exp 1)) := by
  have h : Tendsto (fun n : ℕ => 1 / exp 1 + 1 / (n:ℝ)) atTop (𝓝 (1 / exp 1)) := by
    simpa using (tendsto_const_nhds (x:=1/exp 1)).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' cutoff_limit h ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (optimum_spec (n:=n) (by omega)).2 _ (cutoff_valid hn).1 (cutoff_valid hn).2
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact uniform_upper (optimum_spec hn).1.1 (optimum_spec hn).1.2

end
end CLRS.Prob.Online
