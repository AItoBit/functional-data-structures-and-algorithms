import Divide.Master

/-! # Theorem 4.1 and Exercise 4.6-3

We compare a recurrence to explicit upper and lower bounds on shifted sizes.
The three cases work for arbitrary real branching factors and divisors. -/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Master
variable {a b d p ε c : ℝ} {q : ℕ → ℕ} {T f g : Cost}

theorem upper_pow {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p) (hy : 0 < y)
    (h : b * y ≤ x) : b ^ p * y ^ p ≤ x ^ p := by
  rw [← Real.mul_rpow (by linarith : 0 ≤ b) hy.le]
  exact Real.rpow_le_rpow (by have := zero_lt_one.trans hb; positivity) h hp

theorem lower_pow {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p) (hx : 0 < x)
    (hy : 0 < y) (h : x ≤ b * y) : x ^ p ≤ b ^ p * y ^ p := by
  rw [← Real.mul_rpow (by linarith : 0 ≤ b) hy.le]
  exact Real.rpow_le_rpow hx.le h hp

/-- A positive sequence dominating the work at its children dominates the
homogeneous power. This accounts for nonvanishing base-case costs. -/
theorem leaf_lower (s : Split b q) (hp : 0 ≤ p) (ht : positive T)
    (h : ∀ᶠ n in atTop, b ^ p * T (q n) ≤ T n) : power p =O[atTop] T := by
  obtain ⟨D,_,hs⟩ := s.shifts
  have hb := zero_lt_one.trans s.base
  refine (weight_theta D p).isBigO_symm.trans
    (compare s (a := b^p) (by positivity) (weight_pos D p).le ht
      (u := fun _ => 0) (v := fun _ => 0) ?_ ?_ (Eventually.of_forall fun _ => le_rfl)
      (isBigO_refl _ _))
  · filter_upwards [hs,(shift_top D).eventually_gt_atTop 0,
      ((shift_top D).comp s.top).eventually_gt_atTop 0] with n hn hx hy
    rw [add_zero]
    exact lower_pow s.base hp hx hy hn.2
  · simpa only [add_zero] using h

theorem Rec.leaves (r : Rec a b q T f) :
    power (logb b a) =O[atTop] T := by
  refine leaf_lower r.toSplit (logb_nonneg r.base r.branches) r.cost ?_
  filter_upwards [r.eqn, r.toll] with n he hn
  rw [Real.rpow_logb (zero_lt_one.trans r.base) r.base.ne' (zero_lt_one.trans_le r.branches),he]
  exact le_add_of_nonneg_right hn

theorem Rec.root (r : Rec a b q T f) : f =O[atTop] T := by
  apply IsBigO.of_bound 1
  filter_upwards [r.eqn, r.toll, r.cost, r.top.eventually r.cost] with n he hn ht hq
  rw [one_mul,Real.norm_of_nonneg hn,Real.norm_of_nonneg ht.le,he]
  exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans r.branches) hq.le)

private def discounted (d p ε : ℝ) : Cost :=
  fun n => weight d p n * (1 - shift d n ^ (-ε))

private theorem discount_pos (d p : ℝ) (he : 0 < ε) : positive (discounted d p ε) := by
  filter_upwards [(shift_top d).eventually_gt_atTop 1, weight_pos d p] with n hn hw
  apply mul_pos hw
  rw [sub_pos, Real.rpow_neg (zero_le_one.trans hn.le)]
  exact inv_lt_one_of_one_lt₀ (one_lt_rpow hn he)

private theorem discount_step {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p) (he : 0 < ε)
    (hy : 1 < y) (h : b * y ≤ x) :
    b^p * (y^p * (1 - y^(-ε))) + (b^ε - 1) * x^(p-ε) ≤ x^p * (1 - x^(-ε)) := by
  have hb' := zero_lt_one.trans hb
  have hy' := zero_lt_one.trans hy
  have hx := (mul_pos hb' hy').trans_le h
  have h₁ := upper_pow hb hp hy' h
  have h₂ : b^ε * x^(-ε) ≤ y^(-ε) := by
    have hh := Real.rpow_le_rpow_of_nonpos hy' ((le_div_iff₀ hb').mpr
      (show y * b ≤ x by rwa [mul_comm])) (neg_nonpos.mpr he.le)
    rwa [Real.div_rpow hx.le hb'.le, Real.rpow_neg hb'.le, div_inv_eq_mul, mul_comm] at hh
  have h₃ : 0 < 1 - y^(-ε) := by
    rw [sub_pos, Real.rpow_neg hy'.le]
    exact inv_lt_one_of_one_lt₀ (one_lt_rpow hy he)
  rw [sub_eq_add_neg p, Real.rpow_add hx]
  linarith [mul_le_mul_of_nonneg_right h₁ h₃.le,
    mul_le_mul_of_nonneg_left h₂ (Real.rpow_pos_of_pos hx p).le]

/-- Case 1. Subtract a polynomially smaller term to pay for each level. -/
theorem Rec.small (r : Rec a b q T f) (he : 0 < ε)
    (hf : f =O[atTop] power (logb b a - ε)) : T =Θ[atTop] power (logb b a) := by
  let p := logb b a
  have hp := Real.logb_nonneg r.base r.branches
  obtain ⟨D,_,hs⟩ := r.shifts
  have h₀ := zero_lt_one.trans_le r.branches
  have h₁ := sub_pos.mpr (one_lt_rpow r.base he)
  have hh : T =O[atTop] discounted (-D) p ε := by
    refine compare r.toSplit h₀.le r.cost.le (discount_pos _ _ he)
      (u := f) (v := fun n => (b^ε - 1) * weight (-D) (p-ε) n)
      (r.eqn.mono fun _ h => h.le) ?_ ?_ ?_
    · filter_upwards [hs, ((shift_top (-D)).comp r.top).eventually_gt_atTop 1] with n hn hy
      have hh := discount_step r.base hp he hy hn.1
      rw [Real.rpow_logb (zero_lt_one.trans r.base) r.base.ne' h₀] at hh
      exact hh
    · exact (weight_pos _ _).mono fun _ h => (mul_pos h₁ h).le
    · exact hf.trans (((weight_theta (-D) (p-ε)).const_mul_left h₁.ne').isBigO_symm)
  refine ⟨hh.trans (IsBigO.trans ?_ (weight_theta (-D) p).isBigO), r.leaves⟩
  apply IsBigO.of_bound 1
  filter_upwards [discount_pos (-D) p he, weight_pos (-D) p,
    (shift_top (-D)).eventually_gt_atTop 0] with n hd hw hx
  rw [Real.norm_of_nonneg hd.le,Real.norm_of_nonneg hw.le,one_mul]
  exact mul_le_of_le_one_right hw.le (sub_le_self _ (Real.rpow_pos_of_pos hx _).le)

def weightedLog (d p : ℝ) : Cost := fun n => weight d p n * log (shift d n)

theorem weightedLog_pos (d p : ℝ) : positive (weightedLog d p) := by
  filter_upwards [weight_pos d p, (shift_top d).eventually_gt_atTop 1] with n hw hn
  exact mul_pos hw (log_pos hn)

theorem weightedLog_theta (d p : ℝ) : weightedLog d p =Θ[atTop] (power p * lg) :=
  (weight_theta d p).mul (shifted_log d)

theorem log_upper_step {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p) (hy : 1 < y)
    (h : b * y ≤ x) :
    b^p * (y^p * log y) + log b * x^p ≤ x^p * log x := by
  have h₁ := zero_lt_one.trans hb
  have h₂ := zero_lt_one.trans hy
  have hl := log_le_log (mul_pos h₁ h₂) h
  rw [log_mul h₁.ne' h₂.ne'] at hl
  linarith [mul_le_mul_of_nonneg_right (upper_pow hb hp h₂ h) (log_pos hy).le,
    mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg ((mul_pos h₁ h₂).le.trans h) p)]

theorem log_lower_step {x y : ℝ} (hb : 1 < b) (hp : 0 ≤ p) (hx : 0 < x) (hy : 1 < y)
    (h : x ≤ b * y) :
    x^p * log x ≤ b^p * (y^p * log y) + log b * x^p := by
  have h₂ := zero_lt_one.trans hy
  have hl := log_le_log hx h
  rw [log_mul (zero_lt_one.trans hb).ne' h₂.ne'] at hl
  linarith [mul_le_mul_of_nonneg_right (lower_pow hb hp hx h₂ h) (log_pos hy).le,
    mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hx.le p)]

/-- Case 2. At the critical exponent a logarithmic factor accumulates. -/
theorem Rec.equal (r : Rec a b q T f) (hf : f =Θ[atTop] power (logb b a)) :
    T =Θ[atTop] (power (logb b a) * lg) := by
  let p := logb b a
  have hp := Real.logb_nonneg r.base r.branches
  obtain ⟨D,_,hs⟩ := r.shifts
  have h₀ := zero_lt_one.trans_le r.branches
  have h₁ := log_pos r.base
  constructor
  · refine IsBigO.trans ?_ (weightedLog_theta (-D) p).isBigO
    refine compare r.toSplit h₀.le r.cost.le (weightedLog_pos _ _)
      (u := f) (v := fun n => log b * weight (-D) p n)
      (r.eqn.mono fun _ h => h.le) ?_ ?_ ?_
    · filter_upwards [hs, ((shift_top (-D)).comp r.top).eventually_gt_atTop 1] with n hn hy
      have hh := log_upper_step r.base hp hy hn.1
      rw [Real.rpow_logb (zero_lt_one.trans r.base) r.base.ne' h₀] at hh
      exact hh
    · exact (weight_pos _ _).mono fun _ h => (mul_pos h₁ h).le
    · exact hf.isBigO.trans (((weight_theta (-D) p).const_mul_left h₁.ne').isBigO_symm)
  · refine (weightedLog_theta D p).isBigO_symm.trans ?_
    refine compare r.toSplit h₀.le (weightedLog_pos _ _).le r.cost
      (u := fun n => log b * weight D p n) (v := f) ?_
      (r.eqn.mono fun _ h => h.ge) r.toll ?_
    · filter_upwards [hs,(shift_top D).eventually_gt_atTop 0,
        ((shift_top D).comp r.top).eventually_gt_atTop 1] with n hn hx hy
      have hh := log_lower_step r.base hp hx hy hn.2
      rw [Real.rpow_logb (zero_lt_one.trans r.base) r.base.ne' h₀] at hh
      exact hh
    · exact ((weight_theta D p).const_mul_left h₁.ne').isBigO.trans hf.isBigO_symm

/-- A contraction controls the total by a multiple of the root cost. -/
theorem Rec.regular (r : Rec a b q T f) (hf : positive f) (hc : c < 1)
    (h : ∀ᶠ n in atTop, a * f (q n) ≤ c * f n) : T =Θ[atTop] f := by
  have hn := sub_pos.mpr hc
  refine ⟨compare r.toSplit (zero_le_one.trans r.branches) r.cost.le hf
    (u := f) (v := fun n => (1-c) * f n) (r.eqn.mono fun _ h => h.le) ?_ ?_ ?_,r.root⟩
  · exact h.mono fun n h => by dsimp only; linarith
  · exact hf.mono fun _ h => (mul_pos hn h).le
  · exact (isTheta_rfl.const_mul_left hn.ne').isBigO_symm

/-- Case 3, with the printed polynomial gap and regularity hypotheses. -/
theorem Rec.large (r : Rec a b q T f) (_he : 0 < ε)
    (hf : power (logb b a + ε) =O[atTop] f) (hc : c < 1)
    (h : ∀ᶠ n in atTop, a * f (q n) ≤ c * f n) : T =Θ[atTop] f := by
  refine r.regular ?_ hc h
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp hf
  filter_upwards [hb, power_pos (logb b a + ε),r.toll] with n e hp hn
  rw [Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hn] at e
  exact pos_of_mul_pos_right (hp.trans_le e) hC.le

/-- Exercise 4.6-3. Positivity on a tail is essential, as the zero toll shows. -/
theorem regular_gap (s : Split b q) (ha : 1 ≤ a) (hf : positive f) (hc : c < 1)
    (h : ∀ᶠ n in atTop, a * f (q n) ≤ c * f n) :
    ∃ ε : ℝ, 0 < ε ∧ power (logb b a + ε) =O[atTop] f := by
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨n,hs,hq,hf'⟩ := (h.and ((s.top.eventually hf).and hf)).exists
  have hc' := pos_of_mul_pos_left ((mul_pos ha' hq).trans_le hs) hf'.le
  have hl : a < a/c := (lt_div_iff₀ hc').mpr (by nlinarith)
  have h₁ := logb_lt_logb s.base ha' hl
  refine ⟨_, sub_pos.mpr h₁, ?_⟩
  rw [add_sub_cancel]
  apply leaf_lower s (logb_nonneg s.base (ha.trans hl.le)) hf
  rw [Real.rpow_logb (zero_lt_one.trans s.base) s.base.ne' (ha'.trans hl)]
  filter_upwards [h] with i hi
  rw [div_mul_eq_mul_div, div_le_iff₀ hc',mul_comm (f i)]
  exact hi

end CLRS.Divide.Master
