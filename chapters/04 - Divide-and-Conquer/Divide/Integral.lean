import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Estimating a single interval in the Akra–Bazzi integral

On a fixed multiplicative slice [b x, x], the denominator differs from
x^(p+1) by a bounded factor. The sign of p+1 determines which endpoint
gives the lower bound. The constants are independent of x.
-/

open MeasureTheory Real
namespace CLRS.Divide.Akra

theorem scale_bounds {b x t q : ℝ} (hb : 0 < b) (hx : 0 < x)
    (ht : t ∈ Set.Icc (b * x) x) :
    min 1 (b^q) * x^q ≤ t^q ∧ t^q ≤ max 1 (b^q) * x^q := by
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg hx.le _),
    max_mul_of_nonneg _ _ (Real.rpow_nonneg hx.le _), one_mul, ← mul_rpow hb.le hx.le]
  rcases le_total 0 q with hq | hq
  · exact ⟨min_le_of_right_le (rpow_le_rpow (mul_pos hb hx).le ht.1 hq),
      le_max_of_le_left (rpow_le_rpow ((mul_pos hb hx).le.trans ht.1) ht.2 hq)⟩
  · exact ⟨min_le_of_left_le (rpow_le_rpow_of_nonpos ((mul_pos hb hx).trans_le ht.1) ht.2 hq),
      le_max_of_le_right (rpow_le_rpow_of_nonpos (mul_pos hb hx) ht.1 hq)⟩

private theorem scaled_constant {x : ℝ} (hx : 0 < x) (p b c C v : ℝ) :
    x^p * (∫ _t in (b*x)..x, c * v / (C * x^(p+1))) =
      ((1-b)*c / C) * v := by
  rw [intervalIntegral.integral_const, smul_eq_mul, rpow_add_one hx.ne']
  by_cases h : C = 0
  · simp [h]
  have hp := Real.rpow_pos_of_pos hx p
  field_simp
  ring

theorem slice {b p L U : ℝ} {f : ℝ → ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hl : 0 < L) (hu : 0 < U) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x : ℝ, 0 < x → 0 ≤ f x →
    (∀ t ∈ Set.Icc (b*x) x, L * f x ≤ f t ∧ f t ≤ U * f x) →
    IntervalIntegrable (fun t => f t / t^(p+1)) MeasureTheory.volume (b*x) x →
    l * f x ≤ x^p * (∫ t in (b*x)..x, f t / t^(p+1)) ∧
    x^p * (∫ t in (b*x)..x, f t / t^(p+1)) ≤ u * f x := by
  have hp := sub_pos.mpr hb1
  have hmin : 0 < min 1 (b^(p+1)) := lt_min one_pos (rpow_pos_of_pos hb _)
  have hmax : 0 < max 1 (b^(p+1)) := lt_max_of_lt_left one_pos
  refine ⟨(1-b)*L / max 1 (b^(p+1)), (1-b)*U / min 1 (b^(p+1)),
    div_pos (mul_pos hp hl) hmax, div_pos (mul_pos hp hu) hmin, ?_⟩
  intro x hx hf h H
  have hbx : b * x ≤ x := mul_le_of_le_one_left hx.le hb1.le
  rw [← scaled_constant hx p b L _ (f x), ← scaled_constant hx p b U _ (f x)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
    apply intervalIntegral.integral_mono_on hbx intervalIntegrable_const H
    intro t ht
    have ht' := (mul_pos hb hx).trans_le ht.1
    exact div_le_div₀ ((mul_nonneg hl.le hf).trans (h t ht).1) (h t ht).1
      (Real.rpow_pos_of_pos ht' _) (scale_bounds hb hx ht).2
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
    apply intervalIntegral.integral_mono_on hbx H intervalIntegrable_const
    intro t ht
    exact div_le_div₀ (mul_nonneg hu.le hf) (h t ht).2
      (mul_pos hmin (Real.rpow_pos_of_pos hx _)) (scale_bounds hb hx ht).1

end CLRS.Divide.Akra
