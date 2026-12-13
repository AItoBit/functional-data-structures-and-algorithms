import Growth.Notation
import Growth.Rates
import Growth.Factorial
import Growth.Iteration

/-! # Growth comparisons in the chapter's sign-sensitive notation

The analytic results can be used without converting to norm inequalities.
This file makes the sign hypotheses and the quantifiers on constants explicit.
-/

open Filter Real Asymptotics Topology
noncomputable section
namespace CLRS.Growth

/-- Only strictly positive constants have order Θ(1) with the chapter's signs. -/
theorem constant_theta_one (c : ℝ) :
    BigTheta (fun _ => c) (fun _ => 1) ↔ 0 < c := by
  constructor
  · rintro ⟨a, _, ha, _, h⟩
    obtain ⟨_, _, hc, _⟩ := h.exists
    exact ha.trans_le (by simpa using hc)
  · intro hc
    exact ⟨c, c, hc, hc, Eventually.of_forall fun _ => by simp [hc.le]⟩

/-- Logarithms in any two fixed bases greater than one have the same order. -/
theorem change_base_theta {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    BigTheta (fun n => logb a n) (fun n => logb b n) := by
  have hc := div_pos (log_pos hb) (log_pos ha)
  refine ⟨_, _, hc, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : log b / log a * logb b n = logb a n := by
    rw [logb, logb, div_mul_eq_mul_div, mul_div_cancel₀ _ (log_pos hb).ne']
  rw [he]
  exact ⟨logb_nonneg ha (by exact_mod_cast hn), le_rfl, le_rfl⟩

/-- Exercise 3.2-4, using the same definition for both tests. -/
theorem logarithmic_factorials :
    ¬ PolynomiallyBounded (fun n => (⌈logb 2 n⌉₊.factorial : ℝ)) ∧
    PolynomiallyBounded (fun n => (⌈logb 2 (logb 2 n)⌉₊.factorial : ℝ)) :=
  ⟨fun h => ceil_lg_factorial_not_polynomial h.2,
    Eventually.of_forall fun _ => Nat.cast_nonneg _, ceil_lg_lg_factorial_polynomial⟩

/-- Problem 3-1, directly in terms of all five CLRS predicates. -/
theorem polynomial_bounds {a : ℕ → ℝ} {d : ℕ} (ha : 0 < a d) (k : ℝ) :
    ((d : ℝ) ≤ k → BigO (polyValue a d) (fun n => (n : ℝ) ^ k)) ∧
    (k ≤ (d : ℝ) → BigOmega (polyValue a d) (fun n => (n : ℝ) ^ k)) ∧
    (k = (d : ℝ) → BigTheta (polyValue a d) (fun n => (n : ℝ) ^ k)) ∧
    ((d : ℝ) < k → LittleO (polyValue a d) (fun n => (n : ℝ) ^ k)) ∧
    (k < (d : ℝ) → LittleOmega (polyValue a d) (fun n => (n : ℝ) ^ k)) := by
  obtain ⟨u,l,t,o,w⟩ := polynomialGrowth ha k
  have hp := polyEventuallyPos ha
  have hq : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ k := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have np := hp.mono fun _ h => h.le
  have nq := hq.mono fun _ h => h.le
  exact ⟨fun h => (BigO.iff_isBigO np nq).mpr (u h),
    fun h => bigO_iff_bigOmega.mp ((BigO.iff_isBigO nq np).mpr (l h)),
    fun h => (BigTheta.iff_isTheta np nq).mpr (t h),
    fun h => (LittleO.iff_isLittleO np hq).mpr (o h),
    fun h => littleO_iff_littleOmega.mp ((LittleO.iff_isLittleO nq hp).mpr (w h))⟩

/-- Polylogarithmic growth is strictly slower than any positive power. -/
theorem polylog_bound_strict {f : ℕ → ℝ} (hf : PolylogarithmicallyBounded f)
    {a : ℝ} (ha : 0 < a) : LittleO f (fun n => (n : ℝ) ^ a) := by
  obtain ⟨h,k,hk⟩ := hf
  refine (LittleO.iff_isLittleO h ?_).mpr (hk.trans_isLittleO (polylogLittlePower k ha))
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity

theorem polylog_ratio (b : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => logb 2 n ^ b / (n : ℝ)^a) atTop (𝓝 0) :=
  (polylogLittlePower b ha).tendsto_div_nhds_zero

/-- Every polynomially bounded nonnegative cost is dominated by every fixed
geometric rate with base greater than one. -/
theorem polynomial_bound_strict {f : ℕ → ℝ} (hf : PolynomiallyBounded f)
    {a : ℝ} (ha : 1 < a) : LittleO f (fun n => a ^ n) := by
  obtain ⟨h,k,hk⟩ := hf
  exact (LittleO.iff_isLittleO h (Eventually.of_forall fun _ => pow_pos (zero_lt_one.trans ha) _)).mpr
    (hk.trans_isLittleO (powerLittleExp k ha))

/-- The order-of-magnitude example in §3.2, using the exact integer 10^80. -/
theorem logStar_example_large : logStar ((10 : ℝ)^80) = 5 := by
  have hl : (65536 : ℝ) < 10^80 := by norm_num
  have hu : (10 : ℝ)^80 ≤ (2 : ℝ)^(65536 : ℕ) := by
    calc
      _ ≤ ((2 : ℝ)^4)^80 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ)^(4 * 80 : ℕ) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  have he := logStar_examples
  have h₁ : 4 < logStar ((10 : ℝ)^80) := by
    apply lt_of_not_ge
    intro h
    have hc : (tower2 4 : ℝ) = 65536 := by norm_num [tower2]
    exact not_le_of_gt hl ((logStar_le_iff.mp h).trans_eq hc)
  exact le_antisymm (logStar_le_iff.mpr (hu.trans (logStar_le_iff.mp he.2.2.2.2.le))) h₁

end CLRS.Growth
