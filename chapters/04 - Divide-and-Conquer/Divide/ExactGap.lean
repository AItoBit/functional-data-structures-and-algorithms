import Divide.Master

/-! # The gap above the critical power

CLRS §4.5, Exercises 4.5-4 and 4.5-5. A single logarithm in the toll
turns into two in the answer, even with bounded roundoff at every level.
-/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Master

variable {a b p : ℝ} {T f : Cost} {q : ℕ → ℕ}

private def squareCost (d p : ℝ) : Cost :=
  fun n => weight d p n * log (shift d n)^2

private def linearCost (d p : ℝ) : Cost :=
  fun n => weight d p n * log (shift d n)

private theorem square_positive (d p : ℝ) : positive (squareCost d p) := by
  filter_upwards [weight_pos d p, (shift_top d).eventually_gt_atTop 1] with n hn hs
  exact mul_pos hn (pow_pos (log_pos hs) _)

private theorem square_theta (d p : ℝ) :
    squareCost d p =Θ[atTop] (fun n => power p n * (lg n)^2) :=
  (weight_theta d p).mul ((shifted_log d).pow 2)

private theorem linear_theta (d p : ℝ) :
    linearCost d p =Θ[atTop] (fun n => power p n * lg n) :=
  (weight_theta d p).mul (shifted_log d)

private theorem upper_step {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p)
    (hy : 1 < y) (h : b * y ≤ x) :
    (b ^ p) * (y ^ p * log y ^ 2) + log b * (x ^ p * log x) ≤ x ^ p * log x ^ 2 := by
  have hb' := zero_lt_one.trans hb
  have hy' := zero_lt_one.trans hy
  have hx : 1 < x := (one_lt_mul_of_lt_of_le hb hy.le).trans_le h
  have hw := Real.rpow_le_rpow (mul_pos hb' hy').le h hp
  rw [Real.mul_rpow hb'.le hy'.le] at hw
  have hl := Real.log_le_log (mul_pos hb' hy') h
  rw [Real.log_mul hb'.ne' hy'.ne'] at hl
  have he : log y ^ 2 + log b * log x ≤ log x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hl (log_pos hx).le,
      mul_le_mul_of_nonneg_right (show log y ≤ log x by linarith [log_pos hb]) (log_pos hy).le]
  calc
    _ ≤ x ^ p * (log y ^ 2 + log b * log x) := by
      rw [← mul_assoc, mul_add, mul_left_comm (log b)]
      exact add_le_add (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (zero_lt_one.trans hx).le _)

private theorem lower_step {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p)
    (hy : 1 < y) (hxy : y ≤ x) (h : x ≤ b * y) :
    x ^ p * log x ^ 2 ≤ (b ^ p) * (y ^ p * log y ^ 2) + 2 * log b * (x ^ p * log x) := by
  have hb' := zero_lt_one.trans hb
  have hy' := zero_lt_one.trans hy
  have hx := hy.trans_le hxy
  have hw := Real.rpow_le_rpow (zero_lt_one.trans hx).le h hp
  rw [Real.mul_rpow hb'.le hy'.le] at hw
  have hl := Real.log_le_log (zero_lt_one.trans hx) h
  rw [Real.log_mul hb'.ne' hy'.ne'] at hl
  have he : log x ^ 2 ≤ log y ^ 2 + 2 * log b * log x := by
    nlinarith [mul_le_mul_of_nonneg_right hl (log_pos hx).le, sq_nonneg (log x - log y)]
  calc
    _ ≤ x ^ p * (log y ^ 2 + 2 * log b * log x) :=
      mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc (b^p), mul_left_comm (2 * log b)]
      exact add_le_add (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) le_rfl

/-- The extra logarithm for a toll Θ(n^p lg n), on all natural sizes.
This includes the rounded floor and ceiling recurrences. -/
theorem critical_log_squared (s : Rec a b q T f) (hp : 0 ≤ p) (e : b^p = a)
    (h : f =Θ[atTop] (fun n => power p n * lg n)) :
    T =Θ[atTop] (fun n => power p n * (lg n)^2) := by
  obtain ⟨D,_,hD⟩ := s.shifts
  have hl := log_pos s.base
  constructor
  · apply IsBigO.trans _ (square_theta (-D) p).isBigO
    refine compare s.toSplit (zero_le_one.trans s.branches) s.cost.le (square_positive (-D) p)
      (u := f) (v := fun n => log b * linearCost (-D) p n)
      (s.eqn.mono fun _ he => he.le) ?_ ?_ ?_
    · filter_upwards [hD, ((shift_top (-D)).comp s.top).eventually_gt_atTop 1] with n h₁ h₂
      rw [← e]
      exact upper_step s.base hp h₂ h₁.1
    · filter_upwards [weight_pos (-D) p, (shift_top (-D)).eventually_gt_atTop 1] with n h₁ h₂
      exact (mul_pos hl (mul_pos h₁ (log_pos h₂))).le
    · exact ((h.trans (linear_theta (-D) p).symm).const_mul_right hl.ne').isBigO
  · apply IsBigO.trans (square_theta D p).isBigO_symm
    refine compare s.toSplit (zero_le_one.trans s.branches) (square_positive D p).le s.cost
      (u := fun n => 2 * log b * linearCost D p n) (v := f)
      ?_ (s.eqn.mono fun _ he => he.ge) s.toll ?_
    · filter_upwards [hD, s.lt, ((shift_top D).comp s.top).eventually_gt_atTop 1] with n h₁ h₂ h₃
      have hxy : shift D (q n) ≤ shift D n := add_le_add (Nat.cast_le.mpr h₂.le) le_rfl
      rw [← e]
      exact lower_step s.base hp h₃ hxy h₁.2
    · exact ((h.trans (linear_theta D p).symm).const_mul_right
        (mul_pos (by norm_num : (0:ℝ) < 2) hl).ne').isBigO_symm

/-- §4.5's example between cases 2 and 3. -/
theorem gap_linear (s : Rec 2 2 q T (fun n => (n:ℝ) * lg n)) :
    T =Θ[atTop] (fun n => (n:ℝ) * (lg n)^2) := by
  simpa only [power, rpow_one] using critical_log_squared s one_pos.le (Real.rpow_one 2)
    (by simp only [power, rpow_one]; exact isTheta_rfl)

/-- Exercise 4.5-4. The requested upper bound is sharp. -/
theorem gap_quadratic (s : Rec 4 2 q T (fun n => (n:ℝ)^2 * lg n)) :
    T =Θ[atTop] (fun n => (n:ℝ)^2 * (lg n)^2) := by
  simpa only [power, rpow_two] using critical_log_squared s (p := 2) (by norm_num)
    (by rw [rpow_two]; norm_num) (by simp only [power, rpow_two]; exact isTheta_rfl)

/-- The extra logarithm lies strictly between the critical power and
each larger polynomial power. Consequently none of the three standard
cases applies, for either of the preceding examples. -/
theorem logarithmic_gap (p : ℝ) :
    (¬ ∃ ε : ℝ, 0 < ε ∧ (power p * lg) =O[atTop] power (p-ε)) ∧
    ¬ (power p * lg) =Θ[atTop] power p ∧
    ¬ ∃ ε : ℝ, 0 < ε ∧ power (p+ε) =O[atTop] (power p * lg) := by
  have ht : Tendsto lg atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp cast_top
  have hl : (fun _ : ℕ => (1:ℝ)) =o[atTop] lg :=
    isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp ht))
  have hs : power p =o[atTop] (power p * lg) := by
    simpa only [Pi.mul_def, mul_one] using (isBigO_refl (power p) atTop).mul_isLittleO hl
  have hn := hs.not_isBigO ((power_pos p).mono fun _ h => h.ne').frequently
  refine ⟨?_, fun h => hn h.1, ?_⟩
  · rintro ⟨ε,he,h⟩
    apply hn
    refine h.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [cast_top.eventually_ge_atTop 1, power_pos (p-ε), power_pos p] with n hx hy hz
    rw [one_mul,Real.norm_of_nonneg hy.le,Real.norm_of_nonneg hz.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (sub_le_self _ he.le)
  · rintro ⟨ε,he,h⟩
    have hu : lg =o[atTop] power ε := by
      unfold lg power
      simpa only [lg,logb,div_eq_inv_mul,Function.comp_def,power] using
        ((isLittleO_log_rpow_atTop he).comp_tendsto cast_top).const_mul_left (log 2)⁻¹
    have hgap : (power p * lg) =o[atTop] power (p+ε) := by
      refine ((isBigO_refl (power p) atTop).mul_isLittleO hu).trans_eventuallyEq ?_
      filter_upwards [cast_top.eventually_gt_atTop 0] with n hx
      exact (Real.rpow_add hx p ε).symm
    refine hgap.not_isBigO (Eventually.frequently ?_) h
    filter_upwards [power_pos p, ht.eventually_gt_atTop 0] with n hx hy
    exact (mul_pos hx hy).ne'

/-- The odd inputs have four times the work of the linear baseline. -/
def irregular (n : ℕ) : ℝ := if n % 2 = 0 then n else 4 * (n:ℝ)

/-- Exercise 4.5-5. Take a = 1, b = 2 and ε = 1. At n = 4m+2 the
child costs twice the parent, violating every fixed contraction factor. -/
theorem regularity_counterexample :
    positive irregular ∧ power (logb 2 1 + 1) =O[atTop] irregular ∧
    ¬ ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, 1 * irregular (n/2) ≤ c * irregular n := by
  have hl : ∀ n : ℕ, (n:ℝ) ≤ irregular n := by
    intro n
    unfold irregular
    split
    · exact le_rfl
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨(cast_top.eventually_gt_atTop 0).mono fun i hi => hi.trans_le (hl i),
    IsBigO.of_bound 1 ?_, ?_⟩
  · filter_upwards with n
    simp only [power, logb, log_one, zero_div, zero_add, rpow_one, one_mul]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg ((Nat.cast_nonneg _).trans (hl n))]
    exact hl n
  · rintro ⟨c,hc,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have bad := hN (4*N+2) (by omega)
    rw [one_mul, irregular, if_neg (by omega), irregular, if_pos (by omega),
      show (4*N+2)/2 = 2*N+1 by omega] at bad
    push_cast at bad
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- In Exercise 4.6-3 a nonnegative toll can vanish on the whole tail.
The zero function satisfies any contraction inequality but admits no
polynomial lower bound, even for one child of half the size. -/
theorem zero_toll_regular :
    ∃ f : Cost, nonnegative f ∧ (∀ n, 1 * f (n/2) ≤ (1/2) * f n) ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ power (logb 2 1 + ε) =O[atTop] f := by
  refine ⟨fun _ => 0, Eventually.of_forall fun _ => le_rfl, fun _ => by norm_num, ?_⟩
  rintro ⟨ε,_,h⟩
  obtain ⟨_,_,hh⟩ := isBigO_iff'.mp h
  obtain ⟨n,hn,hp⟩ := (hh.and (power_pos (logb 2 1 + ε))).exists
  rw [Real.norm_of_nonneg hp.le, norm_zero, mul_zero] at hn
  exact (not_le_of_gt hp) hn

end CLRS.Divide.Master
