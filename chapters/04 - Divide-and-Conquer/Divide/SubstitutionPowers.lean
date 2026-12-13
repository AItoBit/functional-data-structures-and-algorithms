import Divide.Trees
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Strengthening the hypothesis and changing variables
Real sizes in the exact divide-by-b and square-root recurrences. -/
open Real Filter Asymptotics
namespace CLRS.Divide.Substitution

private theorem scale_identity {a b x : ℝ} (hb : 1 < b) (ha : b < a) (hx : 0 < x) :
    a * (x / b) ^ logb b a = x ^ logb b a := by
  have hp := zero_lt_one.trans hb
  have hq := hp.trans ha
  rw [Real.div_rpow hx.le hp.le, rpow_logb hp hb.ne' hq, mul_div_cancel₀ _ hq.ne']

/-- Guessing only the leading power overshoots by x, regardless of C.
Subtracting b/(a−b) times x makes the substitution exact. -/
theorem fix_guess {a b x : ℝ} (hb : 1 < b) (ha : b < a) (hx : 0 < x) (C : ℝ) :
    C * x ^ logb b a < a * (C * (x / b) ^ logb b a) + x ∧
    a * (C * (x / b) ^ logb b a - b/(a-b)*(x/b)) + x =
      C * x ^ logb b a - b/(a-b)*x := by
  have h := scale_identity hb ha hx
  have h₀ : a * (b/(a-b)*(x/b)) = x + b/(a-b)*x := by
    have hu := zero_lt_one.trans hb
    have hv := sub_pos.mpr ha
    field_simp
    ring
  constructor <;> linarith [congrArg (C * ·) h]

/-- Exercise 4.3-7. The correction is 3x. -/
theorem thirds_guess {x : ℝ} (hx : 0 < x) (C : ℝ) :
    C * x ^ logb 3 4 < 4 * (C * (x/3) ^ logb 3 4) + x ∧
    4 * (C * (x/3) ^ logb 3 4 - 3*(x/3)) + x = C * x ^ logb 3 4 - 3*x := by
  simpa only [show (3:ℝ)/(4-3) = 3 by norm_num] using
    fix_guess (b := 3) (a := 4) (by norm_num) (by norm_num) hx C

/-- Exercise 4.3-8. The correction is x. -/
theorem halves_guess {x : ℝ} (hx : 0 < x) (C : ℝ) :
    C * x^2 < 4 * (C * (x/2)^2) + x ∧
    4 * (C * (x/2)^2 - x/2) + x = C * x^2 - x := by
  constructor <;> linarith

/-- Substitution induction for both corrected guesses and Exercise 4.3-9.
The positive base cost is bounded on [1,b]. Every larger x is covered by
some interval [1,b^k], so this does not restrict x to powers of b. -/
theorem corrected_power (T : ℝ → ℝ) {a b L H : ℝ}
    (hb : 1 < b) (ha : b < a) (hL : 0 < L) (hH : 0 < H)
    (base : ∀ x, 1 ≤ x → x ≤ b → L ≤ T x ∧ T x ≤ H)
    (step : ∀ x, b < x → T x = a*T (x/b)+x) :
    T =Θ[atTop] (fun x : ℝ => x ^ logb b a) := by
  let p := logb b a
  let d := b / (a-b)
  let C := H + d * b
  have hbp := zero_lt_one.trans hb
  have hap := hbp.trans ha
  have hdp : 0 < d := div_pos hbp (sub_pos.mpr ha)
  have hpp : 0 < p := logb_pos hb (hb.trans ha)
  have hcp : 0 < C := add_pos hH (mul_pos hdp hbp)
  have main (k : ℕ) (x : ℝ) (hx : 1 ≤ x) (hk : x ≤ b ^ k) :
      x ^ p ≤ a/L * T x ∧ T x ≤ C * x ^ p - d*x := by
    induction k generalizing x with
    | zero =>
      have hxb := hk.trans (by simpa using hb.le)
      obtain ⟨hl,hu⟩ := base x hx hxb
      constructor
      · calc
          _ ≤ b ^ p := Real.rpow_le_rpow (zero_le_one.trans hx) hxb hpp.le
          _ = a := rpow_logb hbp hb.ne' hap
          _ = a/L * L := (div_mul_cancel₀ _ hL.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
      · have hv := le_mul_of_one_le_right hcp.le (Real.one_le_rpow hx hpp.le)
        have hw := mul_le_mul_of_nonneg_left hxb hdp.le
        unfold C at *
        linarith
    | succ k ih =>
      by_cases h : x ≤ b
      · obtain ⟨hl,hu⟩ := base x hx h
        constructor
        · calc
            _ ≤ b ^ p := Real.rpow_le_rpow (zero_le_one.trans hx) h hpp.le
            _ = a := rpow_logb hbp hb.ne' hap
            _ = a/L * L := (div_mul_cancel₀ _ hL.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
        · have hv := le_mul_of_one_le_right hcp.le (Real.one_le_rpow hx hpp.le)
          have hw := mul_le_mul_of_nonneg_left h hdp.le
          unfold C at *
          linarith
      have hp := zero_lt_one.trans_le hx
      rw [pow_succ] at hk
      obtain ⟨hl,hu⟩ := ih (x/b) ((one_le_div hbp).mpr (not_le.mp h).le) ((div_le_iff₀ hbp).mpr hk)
      rw [step x (not_le.mp h)]
      constructor
      · rw [← show a * (x / b) ^ p = x ^ p from scale_identity hb ha hp]
        linarith [mul_le_mul_of_nonneg_left hl hap.le, mul_pos (div_pos hap hL) hp]
      · refine (add_le_add_right (mul_le_mul_of_nonneg_left hu hap.le) x).trans ?_
        exact (fix_guess hb ha hp C).2.le
  have tail : ∀ᶠ x in atTop, ‖T x‖ ≤ C * ‖x ^ p‖ ∧ ‖x^p‖ ≤ a/L * ‖T x‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    obtain ⟨k,_,hk⟩ := exists_nat_pow_near hx hb
    obtain ⟨hl,hu⟩ := main (k+1) x hx hk.le
    have hp := zero_lt_one.trans_le hx
    have hxp := Real.rpow_pos_of_pos hp p
    have ht := pos_of_mul_pos_right (hxp.trans_le hl) (div_pos hap hL).le
    rw [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hxp.le]
    exact ⟨hu.trans (sub_le_self _ (mul_pos hdp hp).le), hl⟩
  exact ⟨IsBigO.of_bound _ (tail.mono fun _ h => h.1),
    IsBigO.of_bound _ (tail.mono fun _ h => h.2)⟩

private theorem two_pow_half (x : ℝ) :
    (2:ℝ)^(x/2) = √((2:ℝ)^x) := by
  rw [sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), mul_one_div]

/-- Exercise 4.3-9. Binary logarithm coordinates convert the square root
into a halving. The bound is tight on the full real tail. -/
theorem sqrt_three (T : ℝ → ℝ) {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (base : ∀ x, 2 ≤ x → x ≤ 4 → L ≤ T x ∧ T x ≤ H)
    (step : ∀ x, 4 < x → T x = 3*T (√x) + logb 2 x) :
    T =Θ[atTop] (fun x : ℝ => (logb 2 x) ^ logb 2 3) := by
  have hb : (1:ℝ)<2 := by norm_num
  have ha : (2:ℝ)<3 := by norm_num
  have h4 : (2:ℝ)^(2:ℝ) = 4 := by rw [Real.rpow_two]; norm_num
  have r := corrected_power (fun y : ℝ => T ((2:ℝ)^y)) hb ha hL hH
  have q : (fun y : ℝ => T ((2:ℝ)^y)) =Θ[atTop] (fun y : ℝ => y^logb 2 3) := by
    apply r
    · intro y hy hy'
      exact base _ ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hb.le hy))
        ((rpow_le_rpow_of_exponent_le hb.le hy').trans_eq h4)
    · intro y hy
      dsimp only
      rw [step _ (h4.symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hb hy)), two_pow_half,
        Real.logb_rpow (by norm_num) (by norm_num)]
  have he : T =ᶠ[atTop] (fun y => T ((2:ℝ)^logb 2 y)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [rpow_logb (by norm_num) (by norm_num) hx]
  exact he.trans_isTheta ⟨q.1.comp_tendsto (tendsto_logb_atTop hb),
    q.2.comp_tendsto (tendsto_logb_atTop hb)⟩

/-- The worked change of variables on pp. 86–87, without rounding. -/
theorem sqrt_two (T : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (base : ∀ x, √2 ≤ x → x ≤ 2 → 0 ≤ T x ∧ T x ≤ B)
    (step : ∀ x, 2 < x → T x = 2*T (√x) + logb 2 x) :
    T =Θ[atTop] (fun x : ℝ => logb 2 x * logb 2 (logb 2 x)) := by
  have hb : (1:ℝ)<2 := by norm_num
  have q : (fun y : ℝ => T ((2:ℝ)^y)) =Θ[atTop] (fun y : ℝ => y*logb 2 y) := by
    apply Trees.proportional_split _ (α := 1/2) (c := 1) (by norm_num) (by norm_num) one_pos hB
    · intro y hy hy'
      have hl : (1:ℝ)/2 ≤ y := (le_min le_rfl (by norm_num : (1:ℝ)/2 ≤ 1-1/2)).trans hy
      exact base _ ((sqrt_eq_rpow _).le.trans (rpow_le_rpow_of_exponent_le hb.le hl))
        ((rpow_le_rpow_of_exponent_le hb.le hy').trans_eq (rpow_one _))
    · intro y hy
      rw [step _ ((rpow_one _).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hb hy)),
        show 1/2*y = y/2 by ring, show (1-1/2)*y = y/2 by ring, two_pow_half,
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
  have he : T =ᶠ[atTop] (fun y => T ((2:ℝ)^logb 2 y)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [rpow_logb (by norm_num) (by norm_num) hx]
  exact he.trans_isTheta ⟨q.1.comp_tendsto (tendsto_logb_atTop hb),
    q.2.comp_tendsto (tendsto_logb_atTop hb)⟩

/-- Exercise 4.3-7 with the induction completed on all real sizes. -/
theorem thirds_corrected (T : ℝ → ℝ) {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (base : ∀ x, 1 ≤ x → x ≤ 3 → L ≤ T x ∧ T x ≤ H)
    (step : ∀ x, 3 < x → T x = 4*T (x/3)+x) :
    T =Θ[atTop] (fun x : ℝ => x ^ logb 3 4) :=
  corrected_power T (by norm_num) (by norm_num) hL hH base step

/-- Exercise 4.3-8 with the induction completed on all real sizes. -/
theorem halves_corrected (T : ℝ → ℝ) {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (base : ∀ x, 1 ≤ x → x ≤ 2 → L ≤ T x ∧ T x ≤ H)
    (step : ∀ x, 2 < x → T x = 4*T (x/2)+x) :
    T =Θ[atTop] (fun x : ℝ => x ^ 2) := by
  have p := corrected_power T (by norm_num) (by norm_num) hL hH base step
  have e : logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  simpa only [e, Real.rpow_two] using p

end CLRS.Divide.Substitution
