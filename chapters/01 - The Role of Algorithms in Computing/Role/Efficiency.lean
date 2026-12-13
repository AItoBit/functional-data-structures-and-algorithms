import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Chapter 1, §1.2: efficiency as a technology and exact crossover calculations.
The formulas model the stipulated instruction counts and rates. -/

namespace CLRS.Role

open Filter

/-- Exercise 1.2-2 models the insertion-sort instruction count by this function. -/
def insertionSteps (n : ℕ) : ℝ := 8 * (n : ℝ) ^ 2

/-- The competing merge-sort model uses the real base-two logarithm. -/
noncomputable def mergeSteps (n : ℕ) : ℝ := 64 * (n : ℝ) * Real.logb 2 n

private theorem log2_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

private theorem insertion_beats_iff_power (n : ℕ) (hn : 0 < n) :
    insertionSteps n < mergeSteps n ↔ 2 ^ n < n ^ 8 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hq : (0 : ℝ) < (n : ℝ) ^ 8 := by positivity
  have hlog := Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hp hq
  rw [log2_two_pow, Real.logb_pow] at hlog
  have hscale : (0 : ℝ) < 8 * n := by positivity
  have hcast : ((2 : ℝ) ^ n < (n : ℝ) ^ 8) ↔ ((2 : ℕ) ^ n < n ^ 8) := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [← hcast, ← hlog]
  push_cast
  unfold insertionSteps mergeSteps
  rw [show 8 * (n : ℝ) ^ 2 = (8 * (n : ℝ)) * n by ring,
    show 64 * (n : ℝ) * Real.logb 2 n = (8 * (n : ℝ)) * (8 * Real.logb 2 n) by ring]
  exact mul_lt_mul_left hscale

private theorem power_eight_step {n : ℕ} (hn : 44 ≤ n) : (n + 1) ^ 8 ≤ 2 * n ^ 8 := by
  have hs : (n + 1) * 44 ≤ 45 * n := by omega
  have hpow := Nat.pow_le_pow_left hs 8
  simp only [Nat.mul_pow] at hpow
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 44 ^ 8)
  calc
    (n + 1) ^ 8 * 44 ^ 8 ≤ 45 ^ 8 * n ^ 8 := hpow
    _ ≤ (2 * 44 ^ 8) * n ^ 8 := Nat.mul_le_mul_right _ (by decide)
    _ = (2 * n ^ 8) * 44 ^ 8 := by ring

private theorem power_eight_after (n : ℕ) (hn : 44 ≤ n) : n ^ 8 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    calc
      (44 + k + 1) ^ 8 ≤ 2 * (44 + k) ^ 8 := power_eight_step (by omega)
      _ ≤ 2 * 2 ^ (44 + k) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (44 + k) * 2 := Nat.mul_comm ..

/-- Exercise 1.2-2. The strict crossover is at the integer inputs 2 through 43. -/
theorem insertion_beats_merge_iff (n : ℕ) (hn : 0 < n) :
    insertionSteps n < mergeSteps n ↔ 2 ≤ n ∧ n ≤ 43 := by
  rw [insertion_beats_iff_power n hn]
  constructor
  · intro h
    have hu : n ≤ 43 := by
      by_contra hn'
      exact (not_lt_of_ge (power_eight_after n (by omega))) h
    have hd : 2 ≤ n := by
      by_contra hn'
      have hn1 : n = 1 := by omega
      subst n
      simp at h
    exact ⟨hd, hu⟩
  · rintro ⟨hd, hu⟩
    interval_cases n <;> decide

/-- Exercise 1.2-3. Fifteen is the smallest positive input for which the
quadratic model is faster than the exponential model. -/
theorem quadratic_beats_exponential_first :
    IsLeast {n : ℕ | 0 < n ∧ 100 * n ^ 2 < 2 ^ n} 15 := by
  refine ⟨by decide, ?_⟩
  intro n hn
  change 0 < n ∧ 100 * n ^ 2 < 2 ^ n at hn
  by_contra h
  have hlo : 1 ≤ n := by omega
  have hhi : n ≤ 14 := by omega
  have hslow : 2 ^ n ≤ 100 * n ^ 2 := by interval_cases n <;> decide
  exact (not_lt_of_ge hslow) hn.2

/-- Positive constant factors cannot overwhelm the asymptotic advantage of
the logarithmic factor in the merge-sort model. -/
theorem merge_model_eventually_faster (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∀ᶠ x : ℝ in atTop, c₂ * x * Real.logb 2 x < c₁ * x ^ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps : 0 < c₁ * Real.log 2 / (2 * c₂) := by positivity
  filter_upwards [Real.isLittleO_log_id_atTop.def heps, eventually_ge_atTop (1 : ℝ)]
    with x hsmall hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hlx, abs_of_nonneg hx0.le,
    div_mul_eq_mul_div] at hsmall
  have hprod := (le_div_iff₀ (by positivity : 0 < 2 * c₂)).mp hsmall
  have hhalf : c₂ * Real.logb 2 x ≤ c₁ * x / 2 := by
    rw [Real.logb, ← mul_div_assoc]
    apply (div_le_iff₀ hlog).2
    linarith only [hprod]
  calc
    c₂ * x * Real.logb 2 x = x * (c₂ * Real.logb 2 x) := by ring
    _ ≤ x * (c₁ * x / 2) := mul_le_mul_of_nonneg_left hhalf hx0.le
    _ < c₁ * x ^ 2 := by nlinarith only [mul_pos (mul_pos h₁ hx0) hx0]

theorem merge_model_crossover (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c₂ * (n : ℝ) * Real.logb 2 n < c₁ * (n : ℝ) ^ 2 := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (merge_model_eventually_faster c₁ c₂ h₁ h₂)
  obtain ⟨N, hN⟩ := exists_nat_ge a
  exact ⟨N, fun n hn => ha _ (hN.trans (by exact_mod_cast hn))⟩

/-- The modeled speedup eventually exceeds any fixed positive factor. -/
theorem merge_model_eventually_speedup (c₁ c₂ factor : ℝ)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hf : 0 < factor) :
    ∀ᶠ x : ℝ in atTop, factor * (c₂ * x * Real.logb 2 x) < c₁ * x ^ 2 := by
  filter_upwards [merge_model_eventually_faster c₁ (factor * c₂) h₁ (mul_pos hf h₂)] with x hx
  simpa only [mul_assoc] using hx

theorem input_bytes_ten_million : (8 : ℕ) * 10 ^ 7 = 80 * 10 ^ 6 := by norm_num

/-- Computer A executes (10^{10}) instructions per second, with (2n^2)
instructions for insertion sort. -/
noncomputable def insertionSecondsA (n : ℕ) : ℝ := (2 * (n : ℝ) ^ 2) / 10 ^ 10

/-- Computer B executes (10^7) instructions per second, with
(50 n log_2 n) instructions for merge sort. -/
noncomputable def mergeSecondsB (n : ℕ) : ℝ := (50 * (n : ℝ) * Real.logb 2 n) / 10 ^ 7

theorem insertion_seconds_ten_million : insertionSecondsA (10 ^ 7) = 20000 := by
  norm_num [insertionSecondsA]

private theorem log2_scaled_strict_bounds {n k lo hi : ℕ} (hn : 0 < n)
    (hlo : (2 : ℕ) ^ lo < n ^ k) (hhi : n ^ k < (2 : ℕ) ^ hi) :
    (lo : ℝ) < (k : ℝ) * Real.logb 2 n ∧ (k : ℝ) * Real.logb 2 n < (hi : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (1 : ℝ) < 2 := by norm_num
  have hl := Real.logb_lt_logb hb (by positivity : (0 : ℝ) < (2 : ℝ) ^ lo)
    (by exact_mod_cast hlo : (2 : ℝ) ^ lo < (n : ℝ) ^ k)
  have hu := Real.logb_lt_logb hb (by positivity : (0 : ℝ) < (n : ℝ) ^ k)
    (by exact_mod_cast hhi : (n : ℝ) ^ k < (2 : ℝ) ^ hi)
  rw [log2_two_pow, Real.logb_pow] at hl
  rw [log2_two_pow, Real.logb_pow] at hu
  exact ⟨hl, hu⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem merge_seconds_ten_million :
    1162 < mergeSecondsB (10 ^ 7) ∧ mergeSecondsB (10 ^ 7) < 1163 := by
  have h := log2_scaled_strict_bounds (n := 10 ^ 7) (k := 50) (lo := 1162) (hi := 1163)
    (by norm_num) (by norm_num) (by norm_num)
  unfold mergeSecondsB
  norm_num at h ⊢
  constructor <;> linarith only [h.1, h.2]

theorem log2_thousand : 9 < Real.logb 2 (1000 : ℝ) ∧ Real.logb 2 (1000 : ℝ) < 10 := by
  simpa using log2_scaled_strict_bounds (n := 1000) (k := 1) (lo := 9) (hi := 10)
    (by decide) (by decide) (by decide)

theorem log2_million : 19 < Real.logb 2 (1000000 : ℝ) ∧ Real.logb 2 (1000000 : ℝ) < 20 := by
  simpa using log2_scaled_strict_bounds (n := 1000000) (k := 1) (lo := 19) (hi := 20)
    (by decide) (by decide) (by decide)

theorem insertion_ten_million_over_five_and_a_half_hours :
    (11 : ℝ) / 2 * 60 * 60 < insertionSecondsA (10 ^ 7) := by
  rw [insertion_seconds_ten_million]
  norm_num

theorem merge_ten_million_under_twenty_minutes :
    mergeSecondsB (10 ^ 7) < 20 * 60 := by
  linarith only [merge_seconds_ten_million.2]

theorem merge_ten_million_speedup :
    17 * mergeSecondsB (10 ^ 7) < insertionSecondsA (10 ^ 7) := by
  rw [insertion_seconds_ten_million]
  linarith only [merge_seconds_ten_million.2]

theorem insertion_hundred_million_over_23_days :
    23 * 24 * 60 * 60 < insertionSecondsA (10 ^ 8) := by
  norm_num [insertionSecondsA]

theorem merge_hundred_million_under_four_hours :
    mergeSecondsB (10 ^ 8) < 4 * 60 * 60 := by
  have h := (log2_scaled_strict_bounds (n := 10 ^ 8) (k := 1) (lo := 26) (hi := 27)
    (by decide) (by decide) (by decide)).2
  unfold mergeSecondsB
  norm_num at h ⊢
  linarith only [h]

end CLRS.Role
