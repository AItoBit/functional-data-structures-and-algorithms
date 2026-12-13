import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Factorials and the error in Stirling's formula

CLRS §3.2, equations (3.18), (3.20) and (3.21). For each positive integer
we bound the change of the logarithmic error between consecutive indices.
The first term of the series gives the lower bound. Replacing the coefficients
by 1/3 gives the upper bound, strictly because the next coefficient is 1/5.
The two comparisons telescope to zero at infinity.
-/

open Filter Real Stirling
open scoped Nat Topology Real Asymptotics

namespace CLRS.Growth
noncomputable section

theorem factorial_recursion (n : ℕ) :
    (0)! = 1 ∧ (n + 1)! = (n + 1) * n ! :=
  ⟨Nat.factorial_zero, Nat.factorial_succ n⟩

theorem factorial_product (n : ℕ) : n ! = ∏ i ∈ Finset.range n, (i + 1) :=
  (Finset.prod_range_add_one_eq_factorial n).symm

theorem factorial_weak_bound (n : ℕ) : n ! ≤ n ^ n := Nat.factorial_le_pow n

/-- The factor multiplying the correction in Stirling's formula. -/
def stirlingMain (n : ℕ) : ℝ := √(2 * π * n) * (n / exp 1) ^ n

/-- The logarithm of the correction, used for positive indices. -/
def robbinsError (n : ℕ) : ℝ := log (stirlingSeq n) - log (√π)

private lemma lower_step (x : ℝ) (hx : 1 ≤ x) :
    1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) <
      1 / 3 * (1 / (2 * x + 1)) ^ 2 := by
  have hx' : 0 < x := by linarith
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma upper_step (x : ℝ) (hx : 0 < x) :
    1 / 3 * ((1 / (2 * x + 1)) ^ 2 / (1 - (1 / (2 * x + 1)) ^ 2)) =
      1 / (12 * x) - 1 / (12 * (x + 1)) := by
  have h : 1 - (1 / (2 * x + 1)) ^ 2 = 4*x*(x+1)/(2*x+1)^2 := by
    field_simp
    ring
  rw [h]
  field_simp
  ring

private lemma robbins_step (n : ℕ) :
    1 / (12 * (↑(n+1) : ℝ) + 1) - 1 / (12 * (↑(n+2) : ℝ) + 1) <
      log (stirlingSeq (n+1)) - log (stirlingSeq (n+2)) ∧
    log (stirlingSeq (n+1)) - log (stirlingSeq (n+2)) <
      1 / (12 * (↑(n+1) : ℝ)) - 1 / (12 * (↑(n+2) : ℝ)) := by
  let q : ℝ := (1 / (2 * (↑(n+1) : ℝ) + 1)) ^ 2
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := by
    unfold q
    rw [one_div, inv_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (lt_add_of_pos_left _ (by positivity)) two_ne_zero)
  have series := log_stirlingSeq_diff_hasSum n
  have hcast : (↑(n+2) : ℝ) = ↑(n+1) + (1 : ℝ) := by push_cast; ring
  rw [hcast]
  constructor
  · refine (lower_step _ (by simp)).trans_le ?_
    have h := series.summable.le_tsum 0 (fun _ _ => by positivity)
    rw [series.tsum_eq] at h
    norm_num at h ⊢
    exact h
  · rw [← upper_step _ (by positivity)]
    have geom : HasSum (fun k : ℕ => q ^ (k + 1)) (q / (1 - q)) := by
      have h := (hasSum_geometric_of_lt_one hq.le hq').mul_left q
      simp_rw [← pow_succ'] at h
      exact h
    refine hasSum_lt (i := 1) ?_ ?_ series (geom.mul_left (1 / 3))
    · intro k
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
        (by positivity)
    · exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

private lemma correction_limit (a : ℝ) :
    Tendsto (fun n : ℕ => log (stirlingSeq (n+1)) - 1 / (12 * (↑(n+1) : ℝ) + a))
      atTop (𝓝 (log (√π))) := by
  refine (tendsto_add_atTop_iff_nat (f := fun n : ℕ => log (stirlingSeq n) - 1 / (12 * (n : ℝ) + a)) 1).2 ?_
  have hl := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h : Tendsto (fun n : ℕ => 12 * (n : ℝ) + a) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds
  simpa only [sub_zero] using hl.sub (tendsto_const_nhds.div_atTop h (a := (1 : ℝ)))

/-- Robbins' strict two-sided estimate, equation (3.21). -/
theorem robbins_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < robbinsError n ∧ robbinsError n < 1 / (12 * (n : ℝ)) := by
  cases n with
  | zero => omega
  | succ k =>
    let F (a : ℝ) (i : ℕ) := log (stirlingSeq (i+1)) - 1 / (12 * (↑(i+1) : ℝ) + a)
    have h₁ : ∀ i, F 1 (i+1) < F 1 i := by
      intro i
      unfold F
      linarith [(robbins_step i).1]
    have h₂ : ∀ i, F 0 i < F 0 (i+1) := by
      intro i
      simp only [F, add_zero]
      linarith [(robbins_step i).2]
    have lo := (antitone_nat_of_succ_le (fun i => (h₁ i).le)).le_of_tendsto
      (correction_limit 1) (k+1)
    have hi := (monotone_nat_of_le_succ (fun i => (h₂ i).le)).ge_of_tendsto
      (correction_limit 0) (k+1)
    have lower := lo.trans_lt (h₁ k)
    have upper := (h₂ k).trans_le hi
    simp only [F, add_zero] at lower upper
    unfold robbinsError
    constructor <;> linarith

/-- The exact correction in (3.20), with its bounds in (3.21). -/
theorem robbins_formula (n : ℕ) (hn : 1 ≤ n) :
    (n ! : ℝ) = stirlingMain n * exp (robbinsError n) ∧
      1 / (12 * (n : ℝ) + 1) < robbinsError n ∧
      robbinsError n < 1 / (12 * (n : ℝ)) := by
  refine ⟨?_, robbins_bounds n hn⟩
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < stirlingSeq n := by unfold stirlingSeq; positivity
  rw [robbinsError, Real.exp_sub, Real.exp_log hs, Real.exp_log (by positivity), stirlingMain,
      mul_right_comm (2 : ℝ) π, Real.sqrt_mul (by positivity), stirlingSeq]
  field_simp
  ring

/-- Relative error when the main term alone is used. -/
def stirlingRelativeError (n : ℕ) : ℝ := exp (robbinsError n) - 1

/-- (3.18) with explicit witnesses for both constants and the threshold. -/
theorem stirling_explicit (n : ℕ) (hn : 1 ≤ n) :
    (n ! : ℝ) = stirlingMain n * (1 + stirlingRelativeError n) ∧
      (1 / 13 : ℝ) * (1 / (n : ℝ)) ≤ stirlingRelativeError n ∧
      stirlingRelativeError n ≤ (1 / 6 : ℝ) * (1 / (n : ℝ)) := by
  obtain ⟨he, hl, hu⟩ := robbins_formula n hn
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < n := by linarith
  have ha : 0 < robbinsError n := lt_trans (by positivity) hl
  have ha' : robbinsError n ≤ 1 := hu.le.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have he' := Real.abs_exp_sub_one_le (by rwa [abs_of_pos ha] : |robbinsError n| ≤ 1)
  rw [abs_of_pos ha] at he'
  unfold stirlingRelativeError
  refine ⟨by rw [add_sub_cancel, he], ?_, ?_⟩
  · have h : 1 / 13 * (1 / (n : ℝ)) ≤ 1 / (12 * n + 1) := by
      field_simp
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [Real.add_one_le_exp (robbinsError n)]
  · have h : 2 * (1 / (12 * (n : ℝ))) = 1 / 6 * (1 / n) := by ring
    linarith [(le_abs_self (exp (robbinsError n) - 1)).trans he']

/-- Equation (3.18) as an asymptotic statement, with the same error at every index. -/
theorem stirling_theta :
    (∀ n : ℕ, 1 ≤ n → (n ! : ℝ) = stirlingMain n * (1 + stirlingRelativeError n)) ∧
    (stirlingRelativeError =Θ[atTop] fun n : ℕ => 1 / (n : ℝ)) := by
  refine ⟨fun n hn => (stirling_explicit n hn).1,
    Asymptotics.isBigO_iff.mpr ⟨1/6, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨13, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_, hl, hu⟩ := stirling_explicit n hn
    have hr : 0 ≤ stirlingRelativeError n := le_trans (by positivity) hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg
      (by positivity : 0 ≤ 1 / (n : ℝ))] using hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hl := (stirling_explicit n hn).2.1
    have hr : 0 ≤ stirlingRelativeError n := le_trans (by positivity) hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (by positivity)]
    linarith

end
end CLRS.Growth
