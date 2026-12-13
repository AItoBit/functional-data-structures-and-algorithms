import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Factorial growth

Exercises 3.2-3 and 3.2-4 and the factorial comparisons in Problem 3-3.
For the unrounded factorial of a logarithm in the ranking we use the
same ceiling convention as Exercise 3.2-4. All estimates are on natural sizes.
-/

open Filter Asymptotics Real

namespace CLRS.Growth

/-- Exercise 3.2-3. -/
theorem factorial_little_self_pow :
    (fun n : ℕ => (n.factorial : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ n) := by
  refine (isLittleO_iff_tendsto' ?_).mpr tendsto_factorial_div_pow_self_atTop
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact fun h => (ne_of_gt (by positivity : (0 : ℝ) < (n : ℝ) ^ n) h).elim

private theorem fixed_pow_factorial (c : ℝ) :
    (fun n : ℕ => c ^ n) =o[atTop] (fun n : ℕ => (n.factorial : ℝ)) := by
  refine (isLittleO_iff_tendsto ?_).mpr (Real.summable_pow_div_factorial c).tendsto_atTop_zero
  exact fun n h => (Nat.factorial_ne_zero n (Nat.cast_eq_zero.mp h)).elim

/-- Exercise 3.2-3, including the case of base two. -/
theorem pow_little_factorial (c : ℝ) (_hc : 1 < c) :
    (fun n : ℕ => c ^ n) =o[atTop] (fun n : ℕ => (n.factorial : ℝ)) :=
  fixed_pow_factorial c

theorem two_pow_little_factorial :
    (fun n : ℕ => (2 : ℝ) ^ n) =o[atTop] (fun n : ℕ => (n.factorial : ℝ)) :=
  pow_little_factorial 2 (by norm_num)

/-- At least half the factors are at least the integer part of half the size. -/
private theorem factorial_fourth_lower (n : ℕ) (hn : 6 ≤ n) : n ^ n ≤ n.factorial ^ 4 := by
  let m := n / 2
  have hm : 3 ≤ m := by unfold m; omega
  have hnm : n ≤ 2 * m + 1 := by unfold m; omega
  have hmn : m ≤ n := by unfold m; omega
  have hbase : n ≤ m ^ 2 := by nlinarith
  have hpow : 2 * n ≤ (n - m) * 4 := by unfold m; omega
  calc
    n ^ n ≤ (m ^ 2) ^ n := Nat.pow_le_pow_left hbase _
    _ = m ^ (2 * n) := (pow_mul _ _ _).symm
    _ ≤ m ^ ((n - m) * 4) := Nat.pow_le_pow_right (by omega) hpow
    _ = (m ^ (n - m)) ^ 4 := pow_mul _ _ _
    _ ≤ n.factorial ^ 4 := by
      apply Nat.pow_le_pow_left
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
        (Nat.factorial_mul_pow_sub_le_factorial hmn)

/-- Equation (3.19). Constants 1/4 and 1 already suffice for all sizes at least six. -/
theorem lg_factorial_theta :
    (fun n : ℕ => Real.logb 2 n.factorial) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) * Real.logb 2 n) := by
  have h : ∀ᶠ n : ℕ in atTop,
      ‖Real.logb 2 n.factorial‖ ≤ 1 * ‖(n : ℝ) * Real.logb 2 n‖ ∧
      ‖(n : ℝ) * Real.logb 2 n‖ ≤ 4 * ‖Real.logb 2 n.factorial‖ := by
    filter_upwards [eventually_ge_atTop 6] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h3 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    have h4 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h2
    rw [Real.norm_of_nonneg h4, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h3),
      one_mul, ← Real.logb_pow]
    constructor
    · exact Real.logb_le_logb_of_le (by norm_num) (by linarith)
        (by exact_mod_cast Nat.factorial_le_pow n)
    · have h5 : 0 < (n : ℝ) ^ n := pow_pos (by linarith) _
      have h6 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h5
        (show (n : ℝ) ^ n ≤ (n.factorial : ℝ) ^ 4 by exact_mod_cast factorial_fourth_lower n hn)
      rw [Real.logb_pow 2 _ 4] at h6
      norm_num at h6
      exact h6
  exact ⟨IsBigO.of_bound 1 (h.mono fun _ hx => hx.1),
    IsBigO.of_bound 4 (h.mono fun _ hx => hx.2)⟩

private theorem lg_nat_tendsto : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem lg_ceil_tendsto : Tendsto (fun n : ℕ => ⌈Real.logb 2 n⌉₊) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [lg_nat_tendsto.eventually_ge_atTop k] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil _)

/-- The first factorial in Exercise 3.2-4 dominates every real power. -/
theorem rpow_little_lg_factorial (k : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ k) =o[atTop]
      (fun n : ℕ => (⌈Real.logb 2 n⌉₊.factorial : ℝ)) := by
  let p := max k 0
  have hp : 0 ≤ p := le_max_right _ _
  have hk : k ≤ p := le_max_left _ _
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [eventually_ge_atTop 1,
    lg_ceil_tendsto.eventually ((fixed_pow_factorial ((2 : ℝ) ^ p)).bound hc)] with n hn he
  refine le_trans ?_ he
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ p) ^ ⌈Real.logb 2 n⌉₊)]
  calc
    (n : ℝ) ^ k ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hn1 hk
    _ = ((2 : ℝ) ^ (Real.logb 2 n)) ^ p := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) hn0]
    _ ≤ ((2 : ℝ) ^ (⌈Real.logb 2 n⌉₊ : ℝ)) ^ p :=
      Real.rpow_le_rpow (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)) hp
    _ = ((2 : ℝ) ^ p) ^ ⌈Real.logb 2 n⌉₊ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

theorem ceil_lg_factorial_not_polynomial :
    ¬ ∃ k : ℝ, (fun n : ℕ => (⌈Real.logb 2 n⌉₊.factorial : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ k) := by
  rintro ⟨k, hk⟩
  apply (rpow_little_lg_factorial k).not_isBigO _ hk
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) _).ne'

/-- For sufficiently large integer m, m² is below the preceding power of two. -/
private theorem square_lt_dyadic (m : ℕ) (hm : 7 ≤ m) : m ^ 2 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m + 1 - 1 = m - 1 + 1 by omega, pow_succ 2 (m - 1)]
    nlinarith

/-- For large x, taking the ceiling and then a factorial costs at most 2^(2^x). -/
private theorem ceil_factorial_le_double_exp (x : ℝ) (hx : 7 ≤ x) :
    (⌈x⌉₊.factorial : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ x) := by
  let m := ⌈x⌉₊
  have hm : 7 ≤ m := by
    have he : (7 : ℝ) ≤ (⌈x⌉₊ : ℝ) := hx.trans (Nat.le_ceil _)
    exact_mod_cast he
  have he : ((m - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    dsimp [m]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have h : m.factorial ≤ 2 ^ (2 ^ (m - 1)) := by
    calc
      m.factorial ≤ m ^ m := Nat.factorial_le_pow _
      _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (m ^ 2) := by rw [← pow_mul, sq]
      _ ≤ 2 ^ (2 ^ (m - 1)) := Nat.pow_le_pow_right (by decide) (square_lt_dyadic m hm)
  calc
    (m.factorial : ℝ) ≤ (2 : ℝ) ^ (2 ^ (m - 1) : ℕ) := by exact_mod_cast h
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ x) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

/-- The second factorial of Exercise 3.2-4 even admits a linear upper bound. -/
theorem ceil_lg_lg_factorial_linear :
    (fun n : ℕ => (⌈Real.logb 2 (Real.logb 2 n)⌉₊.factorial : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  have h := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp lg_nat_tendsto
  filter_upwards [h.eventually_ge_atTop 7, eventually_gt_atTop 1] with n hn hn1
  have hn2 : (1 : ℝ) < n := by exact_mod_cast hn1
  have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  have hlead := ceil_factorial_le_double_exp (Real.logb 2 (Real.logb 2 n)) hn
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hl,
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < (n : ℝ))] at hlead

theorem ceil_lg_lg_factorial_polynomial :
    ∃ k : ℝ, (fun n : ℕ => (⌈Real.logb 2 (Real.logb 2 n)⌉₊.factorial : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ k) := by
  exact ⟨1, by simpa using ceil_lg_lg_factorial_linear⟩

/-- Keep the first two factors exact instead of bounding all of them by m. -/
private theorem factorial_strip_two (j : ℕ) : (j + 2).factorial ≤ 2 * (j + 2) ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := Nat.factorial_succ _
      _ ≤ (j + 3) * (2 * (j + 2) ^ j) := Nat.mul_le_mul_left _ ih
      _ ≤ (j + 3) * (2 * (j + 3) ^ j) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = 2 * (j + 1 + 2) ^ (j + 1) := by rw [pow_succ]; ring

private theorem next_factorial_upper (m : ℕ) (hm : 2 ≤ m) :
    m * (m + 1).factorial ≤ 4 * m ^ m := by
  have hh : m.factorial ≤ 2 * m ^ (m - 2) := by
    simpa [Nat.sub_add_cancel hm] using factorial_strip_two (m - 2)
  calc
    m * (m + 1).factorial = m * ((m + 1) * m.factorial) := by rw [Nat.factorial_succ]
    _ ≤ m * (2 * m * (2 * m ^ (m - 2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hh)
    _ = 4 * m ^ (m - 2 + 2) := by rw [pow_add]; ring
    _ = 4 * m ^ m := by rw [Nat.sub_add_cancel hm]

/-- Problem 3-3. Rounding up costs one extra factor, absorbed by the saved factors. -/
theorem lg_factorial_little_quasi :
    (fun n : ℕ => (⌈Real.logb 2 n⌉₊.factorial : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ Real.logb 2 (Real.logb 2 n)) := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [lg_nat_tendsto.eventually_ge_atTop (4 / c + 1),
    lg_nat_tendsto.eventually_ge_atTop 3, eventually_gt_atTop 0] with n hc1 hx hn
  let x := Real.logb 2 n
  let m := ⌈x⌉₊ - 1
  have hceil : 3 ≤ ⌈x⌉₊ := by
    have he : (3 : ℝ) ≤ (⌈x⌉₊ : ℝ) := hx.trans (Nat.le_ceil _)
    exact_mod_cast he
  have hm : 2 ≤ m := by unfold m; omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hxpos : 0 < x := by change 3 ≤ x at hx; linarith
  have hmx : (m : ℝ) ≤ x := by
    unfold m
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hxpos.le]
  have hmc : 4 ≤ (m : ℝ) * c := by
    rw [← div_le_iff₀ hc]
    unfold m
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊), Nat.cast_one]
    change 4 / c + 1 ≤ x at hc1
    linarith [Nat.le_ceil x]
  have hp : (x : ℝ) ^ x = (n : ℝ) ^ Real.logb 2 x := by
    calc
      x ^ x = ((2 : ℝ) ^ Real.logb 2 x) ^ x :=
        congrArg (fun y : ℝ => y ^ x) (Real.rpow_logb (by norm_num) (by norm_num) hxpos).symm
      _ = ((2 : ℝ) ^ x) ^ Real.logb 2 x := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (n : ℝ) ^ Real.logb 2 x :=
        congrArg (fun y : ℝ => y ^ Real.logb 2 x)
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity : 0 < (n : ℝ)))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← hp]
  apply le_of_mul_le_mul_left _ hmpos
  calc
    (m : ℝ) * (⌈x⌉₊.factorial : ℝ) = (m : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [show m + 1 = ⌈x⌉₊ by unfold m; omega]
    _ ≤ 4 * (m : ℝ) ^ m := by exact_mod_cast next_factorial_upper m hm
    _ ≤ ((m : ℝ) * c) * (x ^ x) := by
      apply mul_le_mul hmc _ (by positivity) (by positivity)
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le hmone hmx).trans
        (Real.rpow_le_rpow hmpos.le hmx hxpos.le)
    _ = (m : ℝ) * (c * x ^ x) := mul_assoc _ _ _

end CLRS.Growth
