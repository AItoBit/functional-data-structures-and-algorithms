import Growth.Rates

/-! The upper end of the ranking in Problem 3-3. -/

noncomputable section
open Real Asymptotics Filter
namespace CLRS.Growth

/-- A fixed power of n cannot offset a smaller positive geometric base. -/
theorem scaled_geometric_little {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ k * a ^ n) =o[atTop] (fun n : ℕ => b ^ n) := by
  have h := powerLittleExp k ((one_lt_div ha).mpr hab)
  refine (h.mul_isBigO (isBigO_refl (fun n : ℕ => a ^ n) atTop)).congr' .rfl ?_
  filter_upwards with n
  rw [← mul_pow, div_mul_cancel₀ _ ha.ne']

theorem geometric_little {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun n : ℕ => a ^ n) =o[atTop] (fun n : ℕ => b ^ n) := by
  simpa only [Real.rpow_zero, one_mul] using scaled_geometric_little ha hab 0

/-- Taking natural logarithms bounds the exponent by (lg n)², which is o(n).
The intermediate geometric base 5/4 leaves room for a strict comparison. -/
theorem quasi_little_geometric :
    (fun n : ℕ => (n : ℝ) ^ logb 2 (logb 2 n)) =o[atTop]
      (fun n : ℕ => (3 / 2 : ℝ) ^ n) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
    (geometric_little (a := 5 / 4) (by norm_num) (by norm_num))
  have hs : (fun n : ℕ => logb 2 n ^ 2) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    simpa using polylogLittlePower 2 (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hs.bound (log_pos (show (1 : ℝ) < 5 / 4 by norm_num)),
    eventually_gt_atTop 1] with n he hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hl := logb_pos (by norm_num : (1 : ℝ) < 2) hn1
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (5 / 4 : ℝ) ^ n), one_mul]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hn0, Real.log_pow]
  calc
    logb 2 (logb 2 n) * log n = log (logb 2 n) * logb 2 n := by
      simp only [logb]; ring
    _ ≤ logb 2 n ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (log_le_self hl.le) hl.le
    _ ≤ (n : ℝ) * log (5 / 4) := by rw [mul_comm]; exact he

theorem geometric_little_pow :
    (fun n : ℕ => (3 / 2 : ℝ) ^ n) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) :=
  geometric_little (by norm_num) (by norm_num)

theorem scaled_little_exp :
    (fun n : ℕ => (n : ℝ) * (2 : ℝ) ^ n) =o[atTop] (fun n : ℕ => (exp 1) ^ n) := by
  have he : 2 < exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  simpa only [Real.rpow_one] using scaled_geometric_little (by norm_num) he 1

private theorem little_of_factor {p f g : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (h : ∀ᶠ n in atTop, p n * ‖f n‖ ≤ ‖g n‖) : f =o[atTop] g := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [h, (hp.const_mul_atTop hc).eventually_ge_atTop 1] with n hn h1
  calc
    ‖f n‖ = 1 * ‖f n‖ := (one_mul _).symm
    _ ≤ c * p n * ‖f n‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ c * ‖g n‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hc.le

theorem factorial_little_succ :
    (fun n : ℕ => (n.factorial : ℝ)) =o[atTop] (fun n : ℕ => ((n+1).factorial : ℝ)) := by
  refine little_of_factor (tendsto_natCast_atTop_atTop (R := ℝ)) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    Nat.factorial_succ, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by simp) (Nat.cast_nonneg _)

private theorem next_factorial_dyadic (n : ℕ) (hn : 7 ≤ n) :
    2 ^ n * (n + 1).factorial ≤ 2 ^ (2 ^ n) := by
  have h : n + (n + 1) ^ 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  calc
    2 ^ n * (n + 1).factorial ≤ 2 ^ n * (n + 1) ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ ≤ 2 ^ n * (2 ^ (n + 1)) ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (n + (n + 1) ^ 2) := by rw [← pow_mul, ← pow_add, sq]
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h

theorem succ_little_double :
    (fun n : ℕ => ((n+1).factorial : ℝ)) =o[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (2 ^ n : ℕ)) := by
  refine little_of_factor (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) ?_
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (2 ^ n : ℕ))]
  exact_mod_cast next_factorial_dyadic n hn

theorem double_little_next :
    (fun n : ℕ => (2 : ℝ) ^ (2 ^ n : ℕ)) =o[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (2 ^ (n+1) : ℕ)) := by
  refine little_of_factor (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (2 ^ n : ℕ)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (2 ^ (n+1) : ℕ)),
    ← pow_add, pow_succ (2 : ℕ) n]
  exact pow_le_pow_right₀ (by norm_num) (by have := Nat.lt_two_pow_self (n := n); omega)

end CLRS.Growth
