import Prob.StreakAvoid

/-! # Streak tail bounds and Exercise 5.4-7

The strict wording of the exercise uses L ≤ lg n − 2 lg lg n for the
failure event. It holds for every n ≥ 3. At n = 2 its probability is 3/4. -/

namespace CLRS.Prob.Streak
open Real Filter Asymptotics
noncomputable section

def lg (x : ℝ) := logb 2 x

theorem upper_power {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {r : ℝ} (hr : r * lg n ≤ k) :
    tail n k ≤ 1 / (n:ℝ)^(r-1) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hb : (n:ℝ)^r ≤ (2:ℝ)^k := by
    have e := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr
    rw [mul_comm, lg, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hp,
      rpow_natCast] at e
    exact e
  refine (union_bound n k).trans ?_
  rw [rpow_sub hp,rpow_one,div_div_eq_mul_div,one_mul]
  exact div_le_div₀ hp.le (by exact_mod_cast (show n+1-k ≤ n by omega)) (by positivity) hb

theorem upper_r {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    tail n (r * ⌈lg n⌉₊) ≤ 1 / (n:ℝ)^(r-1) := by
  have h : 0 < lg n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hk : 1 ≤ r * ⌈lg n⌉₊ := Nat.mul_pos hr (Nat.ceil_pos.mpr h)
  rw [← Real.rpow_natCast, Nat.cast_sub hr, Nat.cast_one]
  refine upper_power (by omega) hk ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-- Equation (5.9). At least one starting position is unavailable. -/
theorem upper_two {n : ℕ} (hn : 2 ≤ n) : tail n (2 * ⌈lg n⌉₊) < 1 / n := by
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hc : 0 < ⌈lg n⌉₊ := Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) hp)
  have hl := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil (lg n))
  rw [lg, rpow_logb (by norm_num) (by norm_num) (by positivity),rpow_natCast] at hl
  have he : (n:ℝ)^2 ≤ (2:ℝ)^(2 * ⌈lg n⌉₊) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl _
  refine (union_bound n _).trans_lt ?_
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  refine lt_of_lt_of_le ?_ he
  rw [sq]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show n+1-2*⌈lg n⌉₊ < n by omega)) (by positivity)

theorem example_thousand :
    tail 1000 20 < 1/1000 ∧ tail 1000 30 ≤ 1/1000000 := by
  constructor
  · exact (union_bound _ _).trans_lt (by norm_num)
  · exact (union_bound _ _).trans (by norm_num)

private theorem lg_pow {x : ℝ} {a : ℕ} (ha : (2:ℝ)^a ≤ x) : (a:ℝ) ≤ lg x := by
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) ha
  simpa [logb_pow, logb_self_eq_one (by norm_num : (1:ℝ)<2),lg] using hh

private theorem ln2lo : (1:ℝ)/2 ≤ log 2 := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

private theorem ln2hi : log 2 < 3/4 := by
  have hh := Real.log_lt_log (by norm_num : (0:ℝ)<2)
    (by norm_num : (2:ℝ)< (35/32)^8)
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<35/32)]

theorem four_lg {x : ℝ} (hx : 16 ≤ x) : 4 * lg x ≤ x := by
  have hx' : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (by positivity : 0 < x/16)
  rw [Real.log_div hx'.ne' (by norm_num),show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at h
  norm_num at h
  unfold lg Real.logb
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ln2lo)]

/-- Bound the exponent in the avoidance estimate for the largest
permitted integer streak length k. -/
theorem exercise_exponent {x : ℝ} {k : ℕ} (hx : 16 ≤ x)
    (hk : (k:ℝ) ≤ lg x - 2*lg (lg x)) : log x < (x-k)/2^(k+2) := by
  have hx' : 0 < x := by linarith
  have hL : 4 ≤ lg x := by
    simpa using lg_pow (a:=4) (by norm_num; exact hx : (2:ℝ)^4 ≤ x)
  have hp : 0 < lg x := by linarith
  have h₁ : 4 * (k:ℝ) ≤ x := by
    have h := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1 ≤ lg x)
    change 0 ≤ lg (lg x) at h
    linarith [four_lg hx]
  have h₂ : (2:ℝ)^k ≤ x / (lg x)^2 := by
    have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hk
    rw [rpow_natCast, rpow_sub (by norm_num),mul_comm (2:ℝ),rpow_mul (by norm_num),
      rpow_two] at e
    unfold lg at e hp ⊢
    rw [Real.rpow_logb (by norm_num) (by norm_num) hx',
      Real.rpow_logb (by norm_num) (by norm_num) hp] at e
    exact e
  have h₃ : log x < (3/4) * lg x := by
    have e : lg x * log 2 = log x := by
      unfold lg Real.logb
      exact div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    linarith [mul_lt_mul_of_pos_left ln2hi hp]
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 2^(k+2))).mpr
  rw [pow_add]
  have h₄ : (2:ℝ)^k * (lg x)^2 ≤ x := (le_div_iff₀ (by positivity)).mp h₂
  have h₅ : 4 * (2:ℝ)^k * lg x ≤ x := by
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ (2:ℝ)^k * lg x by positivity)]
  exact (mul_lt_mul_of_pos_right h₃ (by positivity : (0:ℝ) < 2^k * 2^2)).trans_le (by linarith)

theorem no_heads (n : ℕ) : failure n 1 = 1 / 2^n := by
  induction n with
  | zero => simp [failure, avg, miss, longest]
  | succ n ih =>
    have ht : (fun t => miss 1 (true::t)) = fun _ => 0 := by
      funext t
      simp [miss, longest, front]
    have hf : (fun t => miss 1 (false::t)) = miss 1 := by
      funext t
      simp [miss, longest, front]
    unfold failure at *
    rw [avg, ht, hf, ih, avg_const, pow_succ]
    ring

private theorem small_threshold {n : ℕ} (hn : 3 ≤ n) (h : n < 16) :
    lg n - 2*lg (lg n) < 1 := by
  have hp : (0:ℝ) < n := by positivity
  have hl : 0 < lg n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1<n by omega))
  have hh : (n:ℝ) < 2 * (lg n)^2 := by
    by_cases h₄ : 4 ≤ n
    · by_cases h₈ : 8 ≤ n
      · have a := lg_pow (x:=n) (a:=3) (by norm_num; exact_mod_cast h₈)
        norm_num at a
        nlinarith [show (n:ℝ) < 16 by exact_mod_cast h]
      · have a := lg_pow (x:=n) (a:=2) (by norm_num; exact_mod_cast h₄)
        norm_num at a
        nlinarith [show (n:ℝ) < 8 by exact_mod_cast (lt_of_not_ge h₈)]
    · have h₃ : n = 3 := by omega
      subst n
      have a := lg_pow (x:=(3:ℝ)^2) (a:=3) (by norm_num)
      unfold lg at *
      rw [logb_pow] at a
      norm_num at a ⊢
      nlinarith
  have e := logb_lt_logb (by norm_num : (1:ℝ)<2) hp hh
  rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num), logb_pow] at e
  norm_num at e
  unfold lg at *
  linarith

def atMost (n : ℕ) (x : ℝ) := avg n (fun t => if (longest t : ℝ) ≤ x then 1 else 0)

theorem atMost_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    atMost n x = failure n (⌊x⌋₊+1) := by
  apply avg_congr
  intro t _
  simp [miss, Nat.lt_succ_iff, Nat.le_floor_iff hx]

theorem two_counterexample : atMost 2 (lg 2 - 2*lg (lg 2)) = 3/4 := by
  simp [lg,logb_self_eq_one (by norm_num : (1:ℝ) < 2),atMost,avg,longest,front]
  norm_num

/-- Exercise 5.4-7, preserving the strict comparison with the real
threshold, including when it is itself integral. -/
theorem exercise_547 {n : ℕ} (hn : 3 ≤ n) :
    atMost n (lg n - 2*lg (lg n)) < 1 / n := by
  have hp : (0:ℝ) < n := by positivity
  by_cases h : n < 16
  · have hs := small_threshold hn h
    have hu : atMost n (lg n - 2*lg (lg n)) ≤ failure n 1 := by
      apply avg_mono
      intro t _
      unfold miss
      split_ifs <;> norm_num
      have e : (1:ℝ) ≤ longest t := by exact_mod_cast (show 1 ≤ longest t by omega)
      linarith
    rw [no_heads] at hu
    exact hu.trans_lt (one_div_lt_one_div_of_lt hp (by exact_mod_cast (Nat.lt_two_pow_self (n:=n))))
  by_cases hx : 0 ≤ lg n - 2*lg (lg n)
  · rw [atMost_eq n hx]
    have he := exercise_exponent (x:=n)
      (by exact_mod_cast (show 16 ≤ n by omega)) (Nat.floor_le hx)
    have hkn : ⌊lg n - 2*lg (lg n)⌋₊ ≤ n := by
      have hs := (div_pos_iff_of_pos_right (by positivity : (0:ℝ)<2^(⌊lg n - 2*lg (lg n)⌋₊+2))).mp
        ((Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ)<n)).trans he)
      exact_mod_cast (sub_pos.mp hs).le
    refine (avoid_exp _ _).trans_lt ?_
    rw [Nat.cast_sub hkn]
    have e := Real.exp_lt_exp.mpr (neg_lt_neg he)
    rwa [Real.exp_neg (log _), Real.exp_log hp, ← one_div] at e
  · have e : atMost n (lg n - 2*lg (lg n)) = 0 := by
      refine Eq.trans (avg_congr (g:=fun _ => 0) ?_) (avg_const _ _)
      intro t _
      exact if_neg (not_le_of_gt ((lt_of_not_ge hx).trans_le (Nat.cast_nonneg _)))
    rw [e]
    positivity

end
end CLRS.Prob.Streak
