import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Int.ModEq

/-! CLRS §3.2. Elementary functions, rounding, remainders and analytic estimates. -/

open Filter Topology Asymptotics Real

namespace CLRS.Growth
noncomputable section

/-- Exercise 3.2-1. Nonnegativity is used only for the product rule. -/
theorem monotone_operations {α : Type*} [Preorder α] {f g : α → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => f x + g x) ∧
    ((∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → Monotone (fun x => f x * g x)) :=
  ⟨hf.add hg, fun h₁ h₂ => hf.mul hg h₁ h₂⟩

theorem monotone_composition {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {f : β → γ} {g : α → β} (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => f (g x)) := hf.comp hg

/-- Equation (3.3), for both positive and negative reals. -/
theorem rounding_bounds (x : ℝ) :
    x - 1 < ⌊x⌋ ∧ (⌊x⌋ : ℝ) ≤ x ∧ x ≤ ⌈x⌉ ∧ (⌈x⌉ : ℝ) < x + 1 :=
  ⟨Int.sub_one_lt_floor x, Int.floor_le x, Int.le_ceil x, Int.ceil_lt_add_one x⟩

theorem rounding_monotone :
    Monotone (Int.floor : ℝ → ℤ) ∧ Monotone (Int.ceil : ℝ → ℤ) :=
  ⟨Int.floor_mono, Int.ceil_mono⟩

theorem rounded_halves (n : ℤ) : ⌈(n : ℝ) / 2⌉ + ⌊(n : ℝ) / 2⌋ = n := by
  apply eq_sub_iff_add_eq.mp
  rw [Int.ceil_eq_iff, Int.cast_sub]
  constructor <;> linarith [Int.floor_le ((n : ℝ) / 2), Int.lt_floor_add_one ((n : ℝ) / 2)]

/-- Equation (3.4). Only the outer divisor needs to be a positive integer. -/
theorem nested_ceiling (x a : ℝ) {b : ℤ} (hb : 0 < b) :
    ⌈(⌈x / a⌉ : ℝ) / b⌉ = ⌈x / (a * b)⌉ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply eq_of_forall_ge_iff
  intro z
  rw [Int.ceil_le, div_le_iff₀ hb', ← Int.cast_mul, Int.cast_le,
    Int.ceil_le, Int.ceil_le, ← div_div, div_le_iff₀ hb', Int.cast_mul]

/-- Equation (3.5). Dividing after taking the inner floor discards no extra units. -/
theorem nested_floor (x a : ℝ) {b : ℤ} (hb : 0 < b) :
    ⌊(⌊x / a⌋ : ℝ) / b⌋ = ⌊x / (a * b)⌋ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply eq_of_forall_le_iff
  intro z
  rw [Int.le_floor, le_div_iff₀ hb', ← Int.cast_mul, Int.cast_le, Int.le_floor,
    Int.le_floor, ← div_div, le_div_iff₀ hb', Int.cast_mul]

/-- Equation (3.6), using the unit gap between distinct integers. -/
theorem ceiling_fraction (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (⌈(a : ℝ) / b⌉ : ℝ) ≤ (a + ((b : ℝ) - 1)) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have lt := (lt_div_iff₀ hb').mp (Int.ceil_eq_iff.mp
    (rfl : ⌈(a : ℝ) / b⌉ = ⌈(a : ℝ) / b⌉)).1
  have gap : (⌈(a : ℝ) / b⌉ - 1) * b < a := by exact_mod_cast lt
  rw [le_div_iff₀ hb']
  have bound : ⌈(a : ℝ) / b⌉ * b ≤ a + (b - 1) := by
    linarith [Int.add_one_le_iff.mpr gap]
  exact_mod_cast bound

/-- Equation (3.7) follows by negating (3.6). -/
theorem floor_fraction (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a : ℝ) - (b - 1)) / b ≤ (⌊(a : ℝ) / b⌋ : ℝ) := by
  have h := ceiling_fraction (-a) hb
  rw [Int.cast_neg, neg_div, Int.ceil_neg, Int.cast_neg] at h
  convert neg_le_neg h using 1
  · rw [← neg_div]
    ring
  · simp

theorem floor_integer_quotient (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ⌊(a : ℝ) / b⌋ = a / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply eq_of_forall_le_iff
  intro z
  rw [Int.le_floor, le_div_iff₀ hb', ← Int.cast_mul, Int.cast_le, Int.le_ediv_iff_mul_le hb]

/-- Equations (3.8) and (3.9). The quotient rounds toward negative infinity. -/
theorem remainder_formula (a : ℤ) {n : ℤ} (hn : 0 < n) :
    a % n = a - n * ⌊(a : ℝ) / n⌋ ∧ 0 ≤ a % n ∧ a % n < n := by
  rw [floor_integer_quotient a hn]
  exact ⟨Int.emod_def a n, Int.emod_nonneg a hn.ne', Int.emod_lt_of_pos a hn⟩

theorem remainders_equal_iff (a b n : ℤ) : a % n = b % n ↔ n ∣ b - a :=
  Int.modEq_iff_dvd

/-- A negative real exponent requires a positive input for the order rule. -/
theorem power_order (a : ℝ) :
    (0 ≤ a → MonotoneOn (fun x : ℝ => x ^ a) (Set.Ici 0)) ∧
    (a ≤ 0 → AntitoneOn (fun x : ℝ => x ^ a) (Set.Ioi 0)) :=
  ⟨fun ha _ hx _ _ h => Real.rpow_le_rpow hx h ha,
   fun ha _ hx _ _ h => Real.rpow_le_rpow_of_nonpos hx h ha⟩

theorem exponential_order {a : ℝ} (ha : 1 ≤ a) : Monotone (fun x : ℝ => a ^ x) :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le ha h

theorem real_power_laws {a : ℝ} (ha : 0 < a) (m n : ℝ) :
    a ^ (0 : ℝ) = 1 ∧ a ^ (1 : ℝ) = a ∧ a ^ (-1 : ℝ) = 1 / a ∧
    (a ^ m) ^ n = a ^ (m * n) ∧ (a ^ m) ^ n = (a ^ n) ^ m ∧
    a ^ m * a ^ n = a ^ (m + n) := by
  refine ⟨Real.rpow_zero _, Real.rpow_one _, by rw [Real.rpow_neg_one, one_div],
    (Real.rpow_mul ha.le m n).symm, ?_, (Real.rpow_add ha m n).symm⟩
  rw [← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, mul_comm m n]

theorem zero_pow_zero_convention : (0 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _

/-- Equation (3.11) includes convergence of the series. -/
theorem exponential_series (x : ℝ) :
    HasSum (fun i : ℕ => x ^ i / (i.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

/-- Equation (3.12) with the equality case. -/
theorem exponential_tangent (x : ℝ) :
    1 + x ≤ exp x ∧ (1 + x = exp x ↔ x = 0) := by
  rw [add_comm]
  exact ⟨Real.add_one_le_exp x, fun h => by
    by_contra hx
    exact (Real.add_one_lt_exp hx).ne h, by rintro rfl; simp⟩

/-- A uniform two-sided Taylor estimate implies (3.13) and controls its error. -/
theorem exponential_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    1 + x + x ^ 2 / 4 ≤ exp x ∧ exp x ≤ 1 + x + x ^ 2 := by
  have err := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at err
  have cubic : |x| ^ 3 ≤ x ^ 2 := by
    rw [pow_succ, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) hx
  constructor <;> linarith [(abs_le.mp err).1, (abs_le.mp err).2, sq_nonneg x]

theorem exponential_remainder_theta :
    (fun x : ℝ => exp x - (1 + x)) =Θ[𝓝 0] (fun x : ℝ => x ^ 2) := by
  have small : ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ 1 := by
    refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun x hx => ?_⟩
    simpa [Real.dist_eq] using hx.le
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [small] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := x ^ 2) (sq_nonneg x), one_mul]
    exact abs_le.mpr ⟨by linarith [(exponential_tangent x).1, sq_nonneg x],
      by linarith [(exponential_quadratic hx).2]⟩
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [small] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := x ^ 2) (sq_nonneg x)]
    linarith [(exponential_quadratic hx).1, le_abs_self (exp x - (1 + x))]

/-- Equation (3.14). -/
theorem exponential_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 (exp x)) :=
  tendsto_one_plus_div_pow_exp x

theorem logarithm_order {b : ℝ} (hb : 1 < b) :
    StrictMonoOn (logb b) (Set.Ioi 0) := Real.strictMonoOn_logb hb

theorem logarithm_laws {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b ≠ 1) (n : ℝ) :
    a = b ^ logb b a ∧ logb c (a * b) = logb c a + logb c b ∧
    logb b (a ^ n) = n * logb b a ∧ logb b (1 / a) = -logb b a ∧
    logb b a = 1 / logb a b := by
  exact ⟨(Real.rpow_logb hb hb' ha).symm, Real.logb_mul ha.ne' hb.ne',
    Real.logb_rpow_eq_mul_logb_of_pos ha, by rw [one_div, Real.logb_inv],
    by rw [one_div, Real.inv_logb]⟩

/-- Equation (3.15). -/
theorem change_log_base (a b : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c ≠ 1) :
    logb b a = logb c a / logb c b :=
  (div_div_div_cancel_right₀ (Real.log_ne_zero_of_pos_of_ne_one hc hc') (log a) (log b)).symm

/-- Equation (3.16), Exercise 3.2-2. The identity also survives totalization
of the log at degenerate bases. -/
theorem log_power_swap {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 < c) :
    a ^ logb b c = c ^ logb b a := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hc, Real.logb, Real.logb]
  congr 1
  ring

/-- The alternating logarithm series in §3.2, with indices starting at zero. -/
theorem logarithm_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ => (-1 : ℝ) ^ i * x ^ (i + 1) / (i + 1)) (log (1 + x)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (show |-x| < 1 by rwa [abs_neg])).neg
  simp only [sub_neg_eq_add, neg_neg] at h
  convert h using 1
  funext i
  rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ (-1 : ℝ)]
  ring

/-- Equation (3.17) holds on the whole real domain of ln(1+x). -/
theorem logarithm_sandwich {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ log (1 + x) ∧ log (1 + x) ≤ x ∧
    (x / (1 + x) = log (1 + x) ↔ x = 0) ∧ (log (1 + x) = x ↔ x = 0) := by
  have h : 0 < 1 + x := by linarith
  by_cases z : x = 0
  · simp [z]
  have h' : 1 + x ≠ 1 := by exact fun he => z (by linarith)
  have left := Real.log_lt_sub_one_of_pos (inv_pos.mpr h) (inv_ne_one.mpr h')
  rw [Real.log_inv] at left
  have identity : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp
  have l : x / (1 + x) < log (1 + x) := by rw [identity]; linarith
  have r : log (1 + x) < x := by linarith [Real.log_lt_sub_one_of_pos h h']
  exact ⟨l.le, r.le, iff_of_false l.ne z, iff_of_false r.ne z⟩

end
end CLRS.Growth
