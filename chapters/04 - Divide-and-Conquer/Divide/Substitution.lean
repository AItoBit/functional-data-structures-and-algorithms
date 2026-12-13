import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! # Substitution with explicit constants

Section 4.3. The lower and upper potentials for the rounded recurrence are
different. This makes the induction valid starting at the original base case.
-/
open Real Filter Asymptotics
namespace CLRS.Divide.Substitution

private theorem floor_half_log (n : ℕ) (hn : 2 ≤ n) :
    logb 2 (↑(n / 2) : ℝ) ≤ logb 2 n - 1 := by
  have hp : (0 : ℝ) < ↑(n/2) := by exact_mod_cast (show 0 < n/2 by omega)
  have hn' : 0 < (n : ℝ) := by positivity
  have h : (↑(n/2) : ℝ) ≤ (n:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n / 2 * 2 ≤ n by omega)
  simpa only [logb_div hn'.ne' (by norm_num : (2:ℝ) ≠ 0),
    logb_self_eq_one (by norm_num : (1:ℝ)<2)] using
    logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp h

/-- Linear tolls and two floor halves. The linear summand in the potential
covers the base cost at size one, where the logarithm vanishes. -/
theorem floor_upper (T : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (h1 : T 1 ≤ C)
    (step : ∀ n : ℕ, 2 ≤ n → T n ≤ 2 * T (n/2) + C * n)
    (n : ℕ) (hn : 1 ≤ n) :
    T n ≤ C * n * (1 + logb 2 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 2 ≤ n
    · have hpos : (1:ℝ) ≤ n := by exact_mod_cast hn
      have ha := ih (n/2) (by omega) (by omega)
      have hb : 1 + logb 2 (↑(n/2) : ℝ) ≤ logb 2 n := by linarith [floor_half_log n h]
      have ht : 2 * (↑(n/2) : ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      have hu := mul_le_mul_of_nonneg_left hb (mul_nonneg hC (Nat.cast_nonneg (n/2)))
      have hv := mul_le_mul_of_nonneg_right ht (mul_nonneg hC (logb_nonneg (by norm_num : (1:ℝ)<2) hpos))
      linarith [step n h]
    · simpa [show n = 1 by omega] using h1

/-- (4.19) and Exercise 4.3-4. The strengthened hypothesis includes T(1). -/
theorem floor_base (T : ℕ → ℝ) (base : T 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n → T n = 2*T (n/2) + n) :
    T 2 = 4 ∧ T 3 = 5 ∧ (∀ C : ℝ, ¬ T 1 ≤ C * 1 * logb 2 1) ∧
    (∀ n : ℕ, 1 ≤ n → T n ≤ (n : ℝ) * (1 + logb 2 n)) := by
  refine ⟨?_, ?_, by simp [base], ?_⟩
  · rw [step 2 (by decide), show 2/2 = (1:ℕ) by decide, base]; norm_num
  · rw [step 3 (by decide), show 3/2 = (1:ℕ) by decide, base]; norm_num
  · intro n hn
    simpa using floor_upper T zero_le_one base.le (fun k hk => by simp [step k hk]) n hn

/-- Exercise 4.3-3. Rounding down no longer loses mass when the lower
potential is expressed in n+1. -/
theorem floor_lower (T : ℕ → ℝ) (base : T 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n → T n = 2*T (n/2) + n) (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℝ)+1) * logb 2 ((n:ℝ)+1) ≤ 2*T n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 2 ≤ n
    · have hpos : (1:ℝ) ≤ n := by exact_mod_cast hn
      have ha := ih (n/2) (by omega) (by omega)
      have hb : (n : ℝ) + 1 ≤ 2 * ((↑(n/2) : ℝ)+1) := by
        exact_mod_cast (show n+1 ≤ 2*(n/2+1) by omega)
      have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
        (by positivity : 0 < (n:ℝ)+1) hb
      rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num)] at hl
      have hu := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)+1)
      have hv := mul_le_mul_of_nonneg_right hb (logb_nonneg (by norm_num : (1:ℝ)<2)
        (show (1:ℝ) ≤ ↑(n/2) + (1:ℝ) by simp))
      linarith [step n h]
    · rw [show n = 1 by omega, base, Nat.cast_one, one_add_one_eq_two, logb_self_eq_one (by norm_num)]

theorem floor_theta (T : ℕ → ℝ) (base : T 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n → T n = 2*T (n/2) + n) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) * logb 2 n) := by
  have h : ∀ᶠ n : ℕ in atTop, ‖T n‖ ≤ 2 * ‖(n:ℝ)*logb 2 n‖ ∧
      ‖(n:ℝ)*logb 2 n‖ ≤ 2 * ‖T n‖ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by positivity
    have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) hn'
    rw [logb_self_eq_one (by norm_num)] at hl
    have hu := (floor_base T base step).2.2.2 n (by omega)
    have h₀ := zero_lt_one.trans_le hl
    have h₁ := (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp (le_add_of_nonneg_right zero_le_one))
      h₀.le (by positivity : 0 ≤ (n:ℝ)+1)).trans (floor_lower T base step n (by omega))
    have ht : 0 ≤ T n := by linarith [mul_pos hp h₀]
    rw [Real.norm_of_nonneg ht, Real.norm_of_nonneg (mul_pos hp h₀).le]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hl hp.le], h₁⟩
  exact ⟨IsBigO.of_bound 2 (h.mono fun _ h => h.1), IsBigO.of_bound 2 (h.mono fun _ h => h.2)⟩

/-- Exercise 4.3-1. -/
theorem previous_linear (T : ℕ → ℝ) (B : ℝ) (hb : 1 ≤ B) (h1 : T 1 ≤ B)
    (step : ∀ n : ℕ, 2 ≤ n → T n = T (n-1) + n)
    (n : ℕ) (hn : 1 ≤ n) : T n ≤ B * (n:ℝ)^2 := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n hn ih =>
    rw [step _ (by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- Exercise 4.3-2. At most k calls remain whenever n ≤ 2^k. -/
theorem ceiling_depth (T : ℕ → ℝ) (step : ∀ n : ℕ, 2 ≤ n → T n = T ((n+1)/2) + 1)
    (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ 2^k) : T n ≤ T 1 + k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hk
    simp [show n = 1 by omega]
  | succ k ih =>
    by_cases h : 2 ≤ n
    · rw [step n h, Nat.cast_succ, ← add_assoc]
      rw [pow_succ] at hk
      exact add_le_add_right (ih ((n+1)/2) (by omega) (by omega)) _
    · rw [show n = 1 by omega]
      exact le_add_of_nonneg_right (by positivity)

theorem ceiling_logarithmic (T : ℕ → ℝ) (step : ∀ n : ℕ, 2 ≤ n → T n = T ((n+1)/2) + 1)
    (n : ℕ) (hn : 2 ≤ n) : T n ≤ (|T 1| + 2) * logb 2 n := by
  have hm : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) hm
  rw [logb_self_eq_one (by norm_num)] at hl
  have hp : 0 < (n:ℝ) := by positivity
  have h : n ≤ 2^⌈logb 2 n⌉₊ := by
    have hu := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mp (Nat.le_ceil _)
    rw [rpow_natCast] at hu
    exact_mod_cast hu
  linarith [ceiling_depth T step n _ (by omega) h, Nat.ceil_lt_add_one (zero_le_one.trans hl),
    le_abs_self (T 1), mul_le_mul_of_nonneg_left hl (abs_nonneg (T 1))]

/-- Exercise 4.3-6. Translating by 34 eliminates the offset of 17. -/
theorem shifted_half (T : ℕ → ℝ) (step : ∀ n : ℕ, 36 ≤ n → T n = 2*T (n/2+17) + n)
    (n : ℕ) (hn : 35 ≤ n) : T n ≤ 2 * (35 + |T 35|) * n * logb 2 n := by
  let C := 35 + |T 35|
  have hc : 0 ≤ C := by unfold C; positivity
  have hb : T (1+34) ≤ C := by unfold C; norm_num; linarith [le_abs_self (T 35)]
  have hs : ∀ m : ℕ, 2 ≤ m → T (m+34) ≤ 2*T (m/2+34) + C*m := by
    intro m hm
    rw [step _ (by omega), show (m+34)/2+17 = m/2+34 by omega, Nat.cast_add]
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold C
    norm_num
    nlinarith [abs_nonneg (T 35)]
  have hv := floor_upper (fun k => T (k+34)) hc hb hs (n-34) (by omega)
  dsimp only at hv
  rw [Nat.sub_add_cancel (by omega)] at hv
  have hp : (0:ℝ) < ↑(n-34 : ℕ) := by exact_mod_cast (show 0 < n-34 by omega)
  have hm : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) hm
  rw [logb_self_eq_one (by norm_num)] at hl
  have hm' : (↑(n-34 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 34
  have hv' : 1 + logb 2 (↑(n-34 : ℕ) : ℝ) ≤ 2 * logb 2 n := by
    linarith [logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hm']
  refine hv.trans ?_
  calc
    _ ≤ C * n * (2 * logb 2 n) := by
      exact (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ C * (↑(n-34 : ℕ) : ℝ))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hc) (by linarith))
    _ = _ := by unfold C; ring

/-- p. 85. The constant correction is used once per child. -/
theorem two_child_correction (T : ℕ → ℝ)
    (step : ∀ n : ℕ, 2 ≤ n → T n = T (n/2) + T ((n+1)/2) + 1)
    (n : ℕ) (hn : 1 ≤ n) : T n = (T 1 + 1) * n - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 2 ≤ n
    · rw [step n h, ih (n/2) (by omega) (by omega), ih ((n+1)/2) (by omega) (by omega)]
      have hs : (↑(n/2) : ℝ) + ↑((n+1)/2) = (n:ℝ) := by
        exact_mod_cast (show n/2+(n+1)/2 = n by omega)
      linear_combination (T 1 + 1) * hs
    · simp [show n = 1 by omega]

end CLRS.Divide.Substitution
