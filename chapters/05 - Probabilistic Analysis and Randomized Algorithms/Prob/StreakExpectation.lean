import Prob.StreakBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Expected longest streak and the indicator estimate

Conversion of the tail bounds into expected length uses only pointwise
inequalities. The asymptotic number of starts allows arbitrary real
multipliers of the logarithm and rounds the window size down. -/

namespace CLRS.Prob.Streak
open Real Asymptotics Filter
noncomputable section

theorem expectation_bounds (n k : ℕ) :
    k * tail n k ≤ expected n ∧ expected n ≤ k + n * tail n k := by
  unfold tail expected
  constructor
  · rw [← avg_mul]
    refine avg_mono fun t _ => ?_
    unfold hit
    split
    · rename_i h
      rw [mul_one]
      exact_mod_cast h
    · simp
  · rw [← avg_mul]
    have h : avg n (fun t => (longest t : ℝ)) ≤
        avg n (fun t => k + n * hit k t) := by
      refine avg_mono fun t ht => ?_
      unfold hit
      have he := longest_le t
      rw [ht] at he
      split
      · rw [mul_one]
        exact_mod_cast (show longest t ≤ k+n by omega)
      · rw [mul_zero,add_zero]
        exact_mod_cast (show longest t ≤ k by omega)
    rw [avg_add, avg_const] at h
    exact h

theorem expectation_upper {n : ℕ} (hn : 2 ≤ n) :
    expected n < 2 * (⌈lg n⌉₊:ℝ) + 1 := by
  have hp : (0:ℝ) < n := by positivity
  refine (expectation_bounds n (2 * ⌈lg n⌉₊)).2.trans_lt ?_
  push_cast
  have hm := mul_lt_mul_of_pos_left (upper_two hn) hp
  rw [mul_one_div, div_self hp.ne'] at hm
  linarith

theorem half_window {n i : ℕ} (hn : 1 ≤ n) (hi : i + ⌊lg n / 2⌋₊ ≤ n) :
    1 / √(n:ℝ) ≤ avg n (atPos i ⌊lg n / 2⌋₊) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hh : 0 ≤ lg n := logb_nonneg (by norm_num) (by exact_mod_cast hn)
  rw [atPos_prob hi]
  apply one_div_le_one_div_of_le (by positivity)
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.floor_le (by positivity : 0 ≤ lg n / 2))
  rw [rpow_natCast,div_eq_mul_one_div,lg,rpow_mul (by norm_num),
    rpow_logb (by norm_num) (by norm_num) hp,← sqrt_eq_rpow] at he
  simpa [lg, div_eq_mul_inv] using he

private theorem large_lg {n : ℕ} (hn : 65536 ≤ n) : 16 ≤ lg n := by
  have h : (2:ℝ)^16 ≤ n := by norm_num; exact_mod_cast hn
  have e := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_pow, logb_self_eq_one (by norm_num)] at e
  norm_num at e
  exact e

/-- Equation (5.11) with an explicit cutoff and constant. -/
theorem lower_half {n : ℕ} (hn : 65536 ≤ n) :
    1 - 1 / n < tail n ⌊lg n / 2⌋₊ := by
  have hl := large_lg hn
  have h₀ : failure n ⌊lg n / 2⌋₊ ≤ atMost n (lg n - 2*lg (lg n)) := by
    refine avg_mono fun t _ => ?_
    unfold miss
    split
    · rename_i h
      have he : (longest t:ℝ) < ⌊lg n/2⌋₊ := by exact_mod_cast h
      have h' := he.trans_le (Nat.floor_le (by linarith : 0 ≤ lg n/2))
      rw [if_pos (show (longest t:ℝ) ≤ lg n - 2*lg (lg n) by linarith [four_lg hl])]
    · split <;> norm_num
  have := h₀.trans_lt (exercise_547 (by omega))
  linarith [complementary n ⌊lg n / 2⌋₊]

theorem expectation_sandwich {n : ℕ} (hn : 65536 ≤ n) :
    lg n ≤ 8 * expected n ∧ expected n ≤ 3 * lg n := by
  have hl := large_lg hn
  constructor
  · have hh : 1/2 ≤ tail n ⌊lg n / 2⌋₊ := by
      have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
        (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n)
      linarith [lower_half hn]
    have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) ⌊lg n/2⌋₊)
    linarith [(expectation_bounds n ⌊lg n/2⌋₊).1,Nat.lt_floor_add_one (lg n/2)]
  · linarith [expectation_upper (by omega : 2 ≤ n),
      Nat.ceil_lt_add_one (by linarith : 0 ≤ lg n)]

theorem expected_theta : expected =Θ[atTop] (fun n : ℕ => lg n) := by
  have hh : ∀ᶠ n : ℕ in atTop, ‖lg n‖ ≤ 8 * ‖expected n‖ ∧ ‖expected n‖ ≤ 3 * ‖lg n‖ := by
    filter_upwards [eventually_ge_atTop 65536] with n hn
    obtain ⟨hl,hu⟩ := expectation_sandwich hn
    have hp := large_lg hn
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ lg n),
      Real.norm_of_nonneg (by linarith : 0 ≤ expected n)]
    exact ⟨hl,hu⟩
  exact ⟨IsBigO.of_bound _ (hh.mono fun _ h => h.2),IsBigO.of_bound _ (hh.mono fun _ h => h.1)⟩

theorem starts_power_bounds {c : ℝ} (hc : 0 < c) {n : ℕ} (h : 1 ≤ n)
    (hsmall : c * lg n ≤ (n:ℝ)/2) :
    (n:ℝ)^(1-c) ≤ 2 * avg n (starts n ⌊c*lg n⌋₊) ∧
      avg n (starts n ⌊c*lg n⌋₊) ≤ 4 * (n:ℝ)^(1-c) := by
  let k := ⌊c*lg n⌋₊
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  have hp : 0 < (n:ℝ) := by positivity
  have h₀ : 0 ≤ lg n := logb_nonneg (by norm_num) hn
  have hk : (k:ℝ) ≤ c * lg n := Nat.floor_le (by positivity)
  have hk' : c * lg n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have eh : (2:ℝ)^(c * lg n) = (n:ℝ)^c := by
    rw [mul_comm, lg, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hp]
  have h₁ : (2:ℝ)^k ≤ (n:ℝ)^c := by
    rw [← eh,← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two hk
  have h₂ : (n:ℝ)^c ≤ (2:ℝ)^k * 2 := by
    rw [← eh, ← pow_succ,← Real.rpow_natCast,Nat.cast_succ]
    exact rpow_le_rpow_of_exponent_le one_le_two hk'.le
  have hkn : k ≤ n+1 := by
    exact_mod_cast (show (k:ℝ) ≤ n+1 by linarith)
  rw [expected_starts, Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one, rpow_sub hp,rpow_one]
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div₀ (by change 0 ≤ 2*((n:ℝ)+1-k); linarith)
      (by change (n:ℝ) ≤ 2*((n:ℝ)+1-k); linarith) (by positivity) h₁
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change ((n:ℝ)+1-k) * (n:ℝ)^c ≤ 4*n*2^k
    have he := mul_le_mul (by linarith : (n:ℝ)+1-k ≤ 2*n) h₂ (by positivity) (by positivity)
    linarith

theorem starts_theta {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => avg n (starts n ⌊c * lg n⌋₊)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^(1-c)) := by
  have hh := ((Real.isLittleO_log_id_atTop.const_mul_left (c / log 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1/2)
  have h₀ : ∀ᶠ n : ℕ in atTop,
      ‖(n:ℝ)^(1-c)‖ ≤ 2 * ‖avg n (starts n ⌊c * lg n⌋₊)‖ ∧
      ‖avg n (starts n ⌊c * lg n⌋₊)‖ ≤ 4 * ‖(n:ℝ)^(1-c)‖ := by
    filter_upwards [hh,eventually_ge_atTop 1] with n he hn
    change ‖c / log 2 * log n‖ ≤ 1/2 * ‖(n:ℝ)‖ at he
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
    have hsmall : c * lg n ≤ (n:ℝ)/2 := by
      have hs := (le_abs_self _).trans he
      rw [lg,Real.logb]
      convert hs using 1 <;> ring
    have hp : 0 ≤ avg n (starts n ⌊c*lg n⌋₊) := by rw [expected_starts]; positivity
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1-c))]
    exact starts_power_bounds hc hn hsmall
  exact ⟨IsBigO.of_bound _ (h₀.mono fun _ h => h.2), IsBigO.of_bound _ (h₀.mono fun _ h => h.1)⟩

theorem starts_half :
    (fun n : ℕ => avg n (starts n ⌊lg n / 2⌋₊)) =Θ[atTop] (fun n : ℕ => √(n:ℝ)) := by
  convert starts_theta (by norm_num : (0:ℝ) < 1 / 2) using 1
  · ext n
    rw [show 1/2*lg n = lg n/2 by ring]
  · ext n
    rw [Real.sqrt_eq_rpow,show (1:ℝ)-1/2 = 1/2 by norm_num]

end
end CLRS.Prob.Streak
