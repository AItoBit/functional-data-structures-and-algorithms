import Divide.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Conditions on the Akra–Bazzi toll, chapter notes p. 113

A derivative bound controls additive fluctuations. It need not bound a
ratio on a multiplicative interval. The power-log example in the notes
works on a sufficiently large tail where the logarithm stays positive.
-/

open Real
namespace CLRS.Divide.Akra

/-- A smooth nonnegative toll with bounded derivative can violate the
lower comparison on arbitrarily large intervals [x/2, x]. -/
theorem derivative_counterexample :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ 1) ∧
      ∀ X L : ℝ, 0 < L → ∃ x ≥ X, ∃ t ∈ Set.Icc (x/2) x, f t < L * f x := by
  refine ⟨fun x => 1 + sin x, fun x => by dsimp only; linarith [neg_one_le_sin x], ?_, ?_⟩
  · intro x
    have h := (Real.hasDerivAt_sin x).const_add 1
    exact ⟨h.differentiableAt, by rw [h.deriv]; exact abs_cos_le_one x⟩
  · intro X L hL
    obtain ⟨k,hk⟩ := exists_nat_gt (max X π / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at hk
    have hx := (le_max_right X π).trans hk.le
    refine ⟨k * (2 * π), (le_max_left X π).trans hk.le, k * (2 * π) - π/2,
      ⟨by linarith, by linarith [pi_pos]⟩, ?_⟩
    have hs : sin (k * (2 * π)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 k
    dsimp only
    rw [sin_sub_pi_div_two, cos_nat_mul_two_pi, hs]
    linarith

/-- Even the toll lg x fails the lower comparison at x = 2 and t = 1. -/
theorem log_endpoint :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, 1 ≤ x →
      ∀ t ∈ Set.Icc (x/2) x, L * logb 2 x ≤ logb 2 t := by
  rintro ⟨L,hL,h⟩
  have he := h 2 (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  rw [logb_self_eq_one (by norm_num), logb_one, mul_one] at he
  exact not_le_of_gt hL he

/-- For the stated power-log example, a uniform two-sided estimate
holds for all real exponents once x ≥ b⁻². -/
theorem power_log_comparable {b : ℝ} (hb : 0 < b) (h1 : b < 1) (α β : ℝ) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ x : ℝ, (b⁻¹)^2 ≤ x →
      ∀ t ∈ Set.Icc (b * x) x,
        L * (x^α * (logb 2 x)^β) ≤ t^α * (logb 2 t)^β ∧
        t^α * (logb 2 t)^β ≤ U * (x^α * (logb 2 x)^β) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hb' : (0:ℝ) < b^α := Real.rpow_pos_of_pos hb _
  have hp' : (0:ℝ) < (1/2:ℝ)^β := Real.rpow_pos_of_pos hp _
  refine ⟨min 1 (b^α) * min 1 ((1/2:ℝ)^β), max 1 (b^α) * max 1 ((1/2:ℝ)^β),
    mul_pos (lt_min one_pos hb') (lt_min one_pos hp'),
    mul_pos (lt_max_of_lt_left one_pos) (lt_max_of_lt_left one_pos), ?_⟩
  intro x hx t ht
  have hx' := (one_lt_pow₀ (one_lt_inv₀ hb |>.mpr h1) two_ne_zero).trans_le hx
  have hpx := zero_lt_one.trans hx'
  have hl := logb_pos (by norm_num : (1:ℝ) < 2) hx'
  have hpt := (mul_pos hb hpx).trans_le ht.1
  have ht' : logb 2 t ∈ Set.Icc (1/2 * logb 2 x) (logb 2 x) := by
    refine ⟨?_, logb_le_logb_of_le (by norm_num) hpt ht.2⟩
    have low := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hx
    rw [logb_pow, logb_inv] at low
    push_cast at low
    have high := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) ht.1
    rw [logb_mul hb.ne' hpx.ne'] at high
    linarith
  obtain ⟨a,c⟩ := scale_bounds (q := α) hb hpx ht
  obtain ⟨d,e⟩ := scale_bounds (q := β) hp hl ht'
  have hptl : 0 < logb 2 t := (mul_pos hp hl).trans_le ht'.1
  rw [mul_mul_mul_comm (min _ _), mul_mul_mul_comm (max _ _)]
  exact ⟨mul_le_mul a d (by positivity) (by positivity),
    mul_le_mul c e (by positivity) (by positivity)⟩

end CLRS.Divide.Akra
