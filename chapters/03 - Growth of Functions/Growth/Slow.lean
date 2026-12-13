import Growth.Rates
import Growth.Elementary
import Growth.Iteration

/-! Problem 3-3. Logarithmic and subpolynomial growth.
The comparisons below use integer inputs throughout. -/
open Filter Real Asymptotics
noncomputable section
namespace CLRS.Growth.Ranking

theorem Ntop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem Ltop : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp Ntop
theorem Stop : Tendsto (fun n : ℕ => logStar n) atTop atTop := tendsto_logStar.comp Ntop
theorem logStop : Tendsto (fun n : ℕ => logb 2 (logStar n)) atTop atTop :=
  Ltop.comp Stop

theorem oneLittle {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    (fun _ : ℕ => (1 : ℝ)) =o[atTop] f :=
  isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp h))

theorem invLgPower :
    (fun n : ℕ => (n : ℝ) ^ (1 / logb 2 n)) =ᶠ[atTop] (fun _ => (2 : ℝ)) := by
  filter_upwards [Ntop.eventually_gt_atTop 1] with n hn
  have hp := log_pos hn
  rw [rpow_def_of_pos (zero_lt_one.trans hn), logb, one_div, inv_div,
    mul_div_cancel₀ _ hp.ne', exp_log (by norm_num)]

theorem starLittlePow :
    (fun n : ℕ => (logStar n : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ logStar n) := by
  simpa only [Function.comp_def, rpow_one] using
    (powerLittleExp 1 (by norm_num : (1 : ℝ) < 2)).comp_tendsto Stop

/-- An exponent gap tending to infinity forces a vanishing exponential ratio. -/
theorem expLittle {f g : ℕ → ℝ} (h : f =o[atTop] g) (hg : Tendsto g atTop atTop) :
    (fun n => exp (f n)) =o[atTop] (fun n => exp (g n)) := by
  have hd : Tendsto (fun n => g n - f n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hg.const_mul_atTop (by norm_num : (0:ℝ) < 1 / 2))
    filter_upwards [hg.eventually_gt_atTop 0, h.bound (by norm_num : (0:ℝ) < 1/2)] with n hn he
    rw [Real.norm_of_nonneg hn.le, Real.norm_eq_abs] at he
    linarith [le_abs_self (f n)]
  refine isLittleO_of_tendsto (fun n hn => absurd hn (exp_pos _).ne') ?_
  simpa only [Function.comp_def, neg_sub, exp_sub] using tendsto_exp_neg_atTop_nhds_zero.comp hd

theorem powStarLittleLogLog :
    (fun n : ℕ => (2 : ℝ) ^ logStar n) =o[atTop] (fun n : ℕ => log (log n)) := by
  have hll : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp Ntop)
  refine (expLittle (logStar_little_log_log_log.const_mul_left (log 2))
    (tendsto_log_atTop.comp hll)).congr' ?_ ?_
  · filter_upwards with n
    rw [mul_comm, exp_nat_mul, exp_log (by norm_num)]
  · filter_upwards [hll.eventually_gt_atTop 0] with n hn
    exact exp_log hn

private theorem sqrtLittle {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    (fun n => √(f n)) =o[atTop] f := by
  have h : (fun n => f n) =o[atTop] (fun n => f n ^ 2) := by
    simpa only [one_mul, pow_two] using (oneLittle hf).mul_isBigO (isBigO_refl f atTop)
  refine (h.sqrt (Eventually.of_forall fun _ => sq_nonneg _)).trans_eventuallyEq ?_
  filter_upwards [hf.eventually_gt_atTop 0] with n hn
  exact sqrt_sq hn.le

theorem logLogLittleRoot :
    (fun n : ℕ => log (log n)) =o[atTop] (fun n : ℕ => √(logb 2 n)) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    (tendsto_log_atTop.comp Ntop)
  have hc : 0 < log 2 := log_pos (by norm_num)
  refine (h.const_mul_right (show (√(log 2))⁻¹ ≠ 0 by positivity)).trans_eventuallyEq ?_
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [logb, Real.sqrt_div (log_natCast_nonneg n), ← Real.sqrt_eq_rpow, div_eq_inv_mul]

theorem rootLittleLog :
    (fun n : ℕ => √(logb 2 n)) =o[atTop] (fun n : ℕ => log n) := by
  refine ((sqrtLittle Ltop).const_mul_right (log_pos (by norm_num : (1:ℝ)<2)).ne').trans_eventuallyEq ?_
  filter_upwards with n
  rw [logb, mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem logLittleLgSq :
    (fun n : ℕ => log n) =o[atTop] (fun n : ℕ => (logb 2 n)^2) := by
  have h := ((oneLittle Ltop).mul_isBigO
    (isBigO_refl (fun n : ℕ => logb 2 n) atTop)).const_mul_left (log 2)
  refine h.congr' ?_ ?_
  · filter_upwards with n
    rw [one_mul, logb, mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  · filter_upwards with n
    rw [pow_two]

theorem lgSqLittleExpRoot :
    (fun n : ℕ => (logb 2 n)^2) =o[atTop] (fun n : ℕ => (2:ℝ)^√(2 * logb 2 n)) := by
  have ht : Tendsto (fun n : ℕ => √(2 * logb 2 n)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
      (Ltop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have h := (isLittleO_pow_exp_pos_mul_atTop 4 (log_pos (by norm_num : (1:ℝ) < 2))).comp_tendsto ht
  refine (h.const_mul_left (1 / 4)).congr' ?_ ?_
  · filter_upwards [Ltop.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by linarith)]
    ring
  · filter_upwards with n
    exact (rpow_def_of_pos (by norm_num : (0:ℝ) < 2) _).symm

theorem sqrtAsPower :
    (fun n : ℕ => (√(2 : ℝ)) ^ logb 2 n) =ᶠ[atTop] (fun n : ℕ => √(n : ℝ)) := by
  filter_upwards [Ntop.eventually_gt_atTop 0] with n hn
  rw [sqrt_eq_rpow, ← rpow_mul (by norm_num), mul_comm, rpow_mul (by norm_num),
    rpow_logb (by norm_num) (by norm_num) hn, sqrt_eq_rpow]

theorem expRootLittleSqrt :
    (fun n : ℕ => (2:ℝ)^√(2 * logb 2 n)) =o[atTop] (fun n : ℕ => (√(2:ℝ)) ^ logb 2 n) := by
  have hc : 0 < log (√2) := log_pos (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])
  have h := ((sqrtLittle Ltop).const_mul_left (log 2 * √2)).const_mul_right hc.ne'
  refine (expLittle h (Ltop.const_mul_atTop hc)).congr' ?_ ?_
  · filter_upwards with n
    rw [Real.sqrt_mul (by norm_num), mul_assoc, ← rpow_def_of_pos (by norm_num)]
  · filter_upwards with n
    exact (rpow_def_of_pos (by positivity : 0 < √(2 : ℝ)) _).symm

theorem sqrtLittleLinear :
    (fun n : ℕ => (√(2:ℝ)) ^ logb 2 n) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
  sqrtAsPower.trans_isLittleO (sqrtLittle Ntop)

theorem binaryLinear :
    (fun n : ℕ => (2:ℝ) ^ logb 2 n) =ᶠ[atTop] (fun n : ℕ => (n : ℝ)) :=
  (Ntop.eventually_gt_atTop 0).mono fun _ hn => Real.rpow_logb (by norm_num) (by norm_num) hn

theorem linearLittleNLogN :
    (fun n : ℕ => (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) * logb 2 n) := by
  simpa only [mul_one] using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO
    (oneLittle Ltop)

theorem nLogNLittleSquare :
    (fun n : ℕ => (n : ℝ) * logb 2 n) =o[atTop] (fun n : ℕ => (n : ℝ)^2) := by
  simpa only [rpow_one, pow_two] using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO
    (polylogLittlePower 1 one_pos)

theorem fourSquare :
    (fun n : ℕ => (4:ℝ) ^ logb 2 n) =ᶠ[atTop] (fun n : ℕ => (n : ℝ)^2) := by
  filter_upwards [Ntop.eventually_gt_atTop 0] with n hn
  rw [log_power_swap 2 (by norm_num) hn,
    show logb 2 4 = 2 by rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, logb_pow,
      logb_self_eq_one (by norm_num)]; norm_num, Real.rpow_two]

theorem quasiIdentity :
    (fun n : ℕ => (logb 2 n) ^ logb 2 n) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) ^ logb 2 (logb 2 n)) := by
  filter_upwards [Ntop.eventually_gt_atTop 0, Ltop.eventually_gt_atTop 0] with n hn hl
  exact log_power_swap 2 hl hn

end CLRS.Growth.Ranking
