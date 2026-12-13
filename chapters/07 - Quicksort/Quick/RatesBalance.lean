import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Recursion trees with two unequal children
Adapted from the recurrence proof in the Chapter 4 formalization.

Both children always carry the full size of their parent between them.
Bounds on the size fractions turn this conservation law into two
inductive estimates, even when different branches stop at different depths.
-/

open Filter Real Asymptotics
namespace CLRS.Quick.Proportional
noncomputable section

private theorem log_decrease {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < -logb 2 r := by
  simpa only [logb_one, neg_pos] using logb_lt_logb (by norm_num : (1:ℝ) < 2) hr hr'

/-- The two inequalities express the level-by-level argument in potential form.
Sizes are measured in units of the base cutoff. The type can represent real
arguments, integer array lengths, or nodes of a tree. -/
theorem split_bounds {X : Type*} (s T : X → ℝ) (left right : X → X)
    {δ ρ B c C : ℝ} (hd : 0 < δ) (hdr : δ ≤ ρ) (hr : ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (_hB : 0 ≤ B)
    (base : ∀ x, δ ≤ s x → s x ≤ 1 → 0 ≤ T x ∧ T x ≤ B * s x)
    (step : ∀ x, 1 < s x →
      s (left x) + s (right x) = s x ∧
      δ * s x ≤ s (left x) ∧ s (left x) ≤ ρ * s x ∧
      δ * s x ≤ s (right x) ∧ s (right x) ≤ ρ * s x ∧
      T (left x) + T (right x) + c * s x ≤ T x ∧
      T x ≤ T (left x) + T (right x) + C * s x)
    (x : X) (hx : δ ≤ s x) :
    (c / -logb 2 δ) * s x * logb 2 (s x) ≤ T x ∧
      T x ≤ B * s x + (C / -logb 2 ρ) * s x * (logb 2 (s x) - logb 2 δ) := by
  have hp := hd.trans_le hdr
  have hd' := log_decrease hd (hdr.trans_lt hr)
  have hr' := log_decrease hp hr
  let L := c / -logb 2 δ
  let U := C / -logb 2 ρ
  have hl : 0 < L := div_pos hc hd'
  have hu : 0 < U := div_pos hC hr'
  have el : L * logb 2 δ = -c := by
    have e : L * -logb 2 δ = c := div_mul_cancel₀ _ hd'.ne'
    linarith
  have eu : U * logb 2 ρ = -C := by
    have e : U * -logb 2 ρ = C := div_mul_cancel₀ _ hr'.ne'
    linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (hd.trans_le hx)) hr
  have hb : ρ ^ k * s x ≤ 1 := ((lt_div_iff₀ (hd.trans_le hx)).mp hk).le
  clear hk
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hb
    have h₀ : logb 2 (s x) ≤ 0 := by
      simpa only [logb_one] using logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (hd.trans_le hx) hb
    have h₁ := sub_nonneg.mpr (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hd hx)
    exact ⟨(mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl.le (hd.le.trans hx)) h₀).trans (base x hx hb).1,
      (base x hx hb).2.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu.le (hd.le.trans hx)) h₁))⟩
  | succ k ih =>
    by_cases h : s x ≤ 1
    · exact ih x hx ((mul_le_of_le_one_left (hd.le.trans hx) (pow_le_one₀ hp.le hr.le)).trans h)
    have hx1 := not_le.mp h
    obtain ⟨hs,ha,ha',hb₁,hb',hlo,hup⟩ := step x hx1
    have bounds (y : X) (hy : δ * s x ≤ s y) (hy' : s y ≤ ρ * s x) :
        L * s y * (logb 2 δ + logb 2 (s x)) ≤ T y ∧
        T y ≤ B * s y + U * s y * (logb 2 ρ + logb 2 (s x) - logb 2 δ) := by
      have hy₀ : δ ≤ s y := (le_mul_of_one_le_right hd.le hx1.le).trans hy
      have hyk : ρ ^ k * s y ≤ 1 := by
        rw [pow_succ, mul_assoc] at hb
        exact (mul_le_mul_of_nonneg_left hy' (pow_nonneg hp.le _)).trans hb
      obtain ⟨a,b⟩ := ih y hy₀ hyk
      have hx₀ := hd.trans_le hx
      have hl' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos hd hx₀) hy
      have hu' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hd.trans_le hy₀) hy'
      rw [logb_mul hd.ne' hx₀.ne'] at hl'
      rw [logb_mul hp.ne' hx₀.ne'] at hu'
      exact ⟨(mul_le_mul_of_nonneg_left hl' (mul_nonneg hl.le (hd.le.trans hy₀))).trans a,
        b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hu' _)
          (mul_nonneg hu.le (hd.le.trans hy₀))) _)⟩
    obtain ⟨a,b⟩ := bounds _ ha ha'
    obtain ⟨d,e⟩ := bounds _ hb₁ hb'
    change L * s x * logb 2 (s x) ≤ T x ∧
      T x ≤ B * s x + U * s x * (logb 2 (s x) - logb 2 δ)
    constructor
    · refine le_trans ?_ ((add_le_add_right (add_le_add a d) (c * s x)).trans hlo)
      rw [← hs]
      linear_combination -(s (left x) + s (right x)) * el
    · refine hup.trans ((add_le_add_right (add_le_add b e) (C * s x)).trans ?_)
      rw [← hs]
      linear_combination (s (left x) + s (right x)) * eu

/-- A common asymptotic comparison for the tree estimates. -/
theorem split_theta {X : Type*} {l : Filter X} {s T : X → ℝ} (hs : Tendsto s l atTop)
    {δ ρ B c C : ℝ} (hd : 0 < δ) (hdr : δ ≤ ρ) (hr : ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B)
    (bounds : ∀ x, δ ≤ s x →
      (c / -logb 2 δ) * s x * logb 2 (s x) ≤ T x ∧
        T x ≤ B * s x + (C / -logb 2 ρ) * s x * (logb 2 (s x) - logb 2 δ)) :
    T =Θ[l] (fun x => s x * logb 2 (s x)) := by
  let L := c / -logb 2 δ
  let U := C / -logb 2 ρ
  have hl : 0 < L := div_pos hc (log_decrease hd (hdr.trans_lt hr))
  have hu : 0 < U := div_pos hC (log_decrease (hd.trans_le hdr) hr)
  have both : ∀ᶠ x in l, L * ‖s x * logb 2 (s x)‖ ≤ ‖T x‖ ∧
      ‖T x‖ ≤ (B + U + U * (-logb 2 δ)) * ‖s x * logb 2 (s x)‖ := by
    filter_upwards [hs.eventually_ge_atTop δ,
      ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hs).eventually_ge_atTop 1] with x hx h1
    change 1 ≤ logb 2 (s x) at h1
    obtain ⟨hlx,hux⟩ := bounds x hx
    have hp := hd.trans_le hx
    have h0 := zero_lt_one.trans_le h1
    rw [Real.norm_of_nonneg (mul_pos hp h0).le,
      Real.norm_of_nonneg ((mul_pos (mul_pos hl hp) h0).le.trans hlx)]
    constructor
    · rwa [← mul_assoc]
    · refine hux.trans ?_
      have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg
        (add_nonneg hB (mul_pos hu (log_decrease hd (hdr.trans_lt hr))).le) hp.le)
      change B * s x + U * s x * (logb 2 (s x) - logb 2 δ) ≤ _
      linarith
  exact ⟨IsBigO.of_bound _ (both.mono fun _ h => h.2),
    IsBigO.of_bound L⁻¹ (both.mono fun _ h => (le_inv_mul_iff₀ hl).mpr h.1)⟩

/-- A fixed proportional split over real sizes.
Only the base costs on the interval reached by the last split matter. -/
theorem proportional_split (T : ℝ → ℝ) {α c B : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) (hB : 0 ≤ B)
    (base : ∀ x, min α (1-α) ≤ x → x ≤ 1 → 0 ≤ T x ∧ T x ≤ B)
    (step : ∀ x, 1 < x → T x = T (α*x) + T ((1-α)*x) + c*x) :
    T =Θ[atTop] (fun n => n * logb 2 n) := by
  let δ := min α (1-α)
  let ρ := max α (1-α)
  have hd : 0 < δ := lt_min hα (by linarith)
  have hr : ρ < 1 := max_lt hα' (by linarith)
  have hdr : δ ≤ ρ := min_le_max
  refine split_theta (s := id) tendsto_id hd hdr hr hc hc (div_nonneg hB hd.le) ?_
  refine split_bounds id T (fun x => α*x) (fun x => (1-α)*x) hd hdr hr hc hc
    (div_nonneg hB hd.le) ?_ ?_
  · intro x hx hx'
    obtain ⟨hl,hu⟩ := base x hx hx'
    refine ⟨hl, hu.trans ?_⟩
    change B ≤ B / δ * x
    exact (div_mul_cancel₀ B hd.ne').ge.trans (mul_le_mul_of_nonneg_left hx (div_nonneg hB hd.le))
  · intro x hx
    change 1 < x at hx
    have h := (zero_lt_one.trans hx).le
    exact ⟨by dsimp; ring, mul_le_mul_of_nonneg_right (min_le_left _ _) h,
      mul_le_mul_of_nonneg_right (le_max_left _ _) h,
      mul_le_mul_of_nonneg_right (min_le_right _ _) h,
      mul_le_mul_of_nonneg_right (le_max_right _ _) h,
      (step x hx).ge, (step x hx).le⟩

theorem equal_split (T : ℝ → ℝ) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (base : ∀ x, 1/2 ≤ x → x ≤ 1 → 0 ≤ T x ∧ T x ≤ B)
    (step : ∀ x, 1 < x → T x = 2*T (x/2) + c*x) :
    T =Θ[atTop] (fun n => n * logb 2 n) := by
  refine proportional_split T (α := 1/2) (by norm_num) (by norm_num) hc hB ?_ ?_
  · simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num,min_self] using base
  · intro x hx
    rw [step x hx,show (1:ℝ)-1/2 = 1/2 by norm_num,show (1:ℝ)/2*x = x/2 by ring]
    ring

theorem nine_to_one (T : ℝ → ℝ) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (base : ∀ x, 1/10 ≤ x → x ≤ 1 → 0 ≤ T x ∧ T x ≤ B)
    (step : ∀ x, 1 < x → T x = T (x/10) + T (9*x/10) + c*x) :
    T =Θ[atTop] (fun n => n * logb 2 n) := by
  refine proportional_split T (α := 1/10) (by norm_num) (by norm_num) hc hB ?_ ?_
  · simpa only [min_eq_left (show (1:ℝ)/10 ≤ 1-1/10 by norm_num)] using base
  · intro x hx
    simpa only [show (1:ℝ)/10*x = x/10 by ring,
      show (1-(1:ℝ)/10)*x=9*x/10 by ring] using step x hx

end
end CLRS.Quick.Proportional
