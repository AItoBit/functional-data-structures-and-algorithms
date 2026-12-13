import Growth.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! CLRS §3.1. The connection to norm-based asymptotics, the examples from
the text, and Exercises 3.1-1 to 3.1-8. Theorem 3.1 is in Growth.Bounds. -/

open Filter Asymptotics
open scoped Topology

namespace CLRS.Growth
noncomputable section

variable {f g : ℕ → ℝ}

/-- The sign conditions let us drop both norms in Mathlib's definition. -/
theorem BigO.iff_isBigO (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    BigO f g ↔ f =O[atTop] g := by
  rw [isBigO_iff']
  constructor
  · rintro ⟨c, hc, H⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [H, hg] with n p q
    simpa only [Real.norm_eq_abs, abs_of_nonneg p.1, abs_of_nonneg q] using p.2
  · rintro ⟨c, hc, H⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [H, hf, hg] with n p q r
    exact ⟨q, by simpa only [Real.norm_eq_abs, abs_of_nonneg q, abs_of_nonneg r] using p⟩

theorem BigTheta.iff_isTheta (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    BigTheta f g ↔ f =Θ[atTop] g := by
  rw [bigTheta_iff, ← bigO_iff_bigOmega, BigO.iff_isBigO hf hg, BigO.iff_isBigO hg hf]
  rfl

/-- Strict comparison needs eventual positivity of the reference function.
With zero reference, Mathlib allows the zero function but CLRS does not. -/
theorem LittleO.iff_isLittleO (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 < g n) :
    LittleO f g ↔ f =o[atTop] g := by
  constructor
  · intro H
    apply isLittleO_iff.mpr
    intro c hc
    filter_upwards [H c hc, hg] with n p q
    simpa only [Real.norm_eq_abs, abs_of_nonneg p.1, abs_of_pos q] using p.2.le
  · intro H c hc
    filter_upwards [H.bound (half_pos hc), hf, hg] with n p q r
    simp only [Real.norm_eq_abs, abs_of_nonneg q, abs_of_pos r] at p
    exact ⟨q, p.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc) r)⟩

/-- Equation (3.1). -/
theorem LittleO.ratio_zero (h : LittleO f g) : Tendsto (fun n => f n / g n) atTop (𝓝 0) := by
  have H := h 1 one_pos
  have hf : ∀ᶠ n in atTop, 0 ≤ f n := H.mono fun _ p => p.1
  have hg : ∀ᶠ n in atTop, 0 < g n := H.mono fun _ p => by
    simpa only [one_mul] using p.1.trans_lt p.2
  exact ((LittleO.iff_isLittleO hf hg).mp h).tendsto_div_nhds_zero

/-- The ratio formulation of little omega requires a nonzero denominator. -/
theorem LittleOmega.ratio_top (h : LittleOmega f g) (hg : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => f n / g n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [h (max 1 b) (lt_max_of_lt_left one_pos), hg] with n p q
  exact (le_max_right 1 b).trans ((le_div_iff₀ q).mpr p.2.le)

/-! ### Exercises -/

/-- 3.1-1. Constants 1/2 and 1 work simultaneously. -/
theorem max_theta_sum (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    BigTheta (fun n => max (f n) (g n)) (fun n => f n + g n) := by
  refine ⟨1/2, 1, by norm_num, one_pos, ?_⟩
  filter_upwards [hf, hg] with n p q
  simp only [one_mul]
  exact ⟨by positivity, by linarith [le_max_left (f n) (g n), le_max_right (f n) (g n)],
    max_le (le_add_of_nonneg_right q) (le_add_of_nonneg_left p)⟩

/-- 3.1-2, equation (3.2). The offset may be negative and the exponent need not be integral. -/
theorem shifted_power_theta (a b : ℝ) (hb : 0 < b) :
    BigTheta (fun n => (n + a) ^ b) (fun n => (n : ℝ) ^ b) := by
  refine ⟨(1/2 : ℝ)^b, (2 : ℝ)^b, by positivity, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * |a|))]
    with n hn
  change 2 * |a| ≤ (n : ℝ) at hn
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₁ : 1/2 * (n : ℝ) ≤ n + a := by linarith [neg_le_abs a]
  have h₂ : (n : ℝ) + a ≤ 2 * n := by linarith [le_abs_self a]
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) hn', ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn']
  have hp : (0 : ℝ) ≤ 1/2 * n := by positivity
  exact ⟨Real.rpow_nonneg hp _, Real.rpow_le_rpow hp h₁ hb.le,
    Real.rpow_le_rpow (hp.trans h₁) h₂ hb.le⟩

/-- 3.1-3. A set of functions is not a lower bound. Reading "at least O(n²)"
existentially makes the statement true of every nonnegative time, even zero. -/
theorem at_least_bigO_vacuous (ht : ∀ᶠ n in atTop, 0 ≤ f n) :
    ∃ h : ℕ → ℝ, BigO h (fun n => (n : ℝ)^2) ∧ ∀ᶠ n in atTop, h n ≤ f n :=
  ⟨fun _ => 0, ⟨1, one_pos, Eventually.of_forall fun _ => ⟨le_rfl, by positivity⟩⟩, ht⟩

/-- Reading "at least" universally instead would exclude even the exact cost n². -/
theorem at_least_bigO_universal_fails :
    ¬ ∀ h : ℕ → ℝ, BigO h (fun n => (n : ℝ)^2) → ∀ᶠ n in atTop, h n ≤ (n : ℝ)^2 := by
  intro H
  have K := H (fun n => 2 * (n : ℝ)^2)
    ⟨2, by norm_num, Eventually.of_forall fun _ => ⟨by positivity, le_rfl⟩⟩
  obtain ⟨n, hn, h⟩ := (K.and (eventually_gt_atTop 0)).exists
  have hpos : 0 < (n : ℝ)^2 := by positivity
  change 2 * (n : ℝ)^2 ≤ (n : ℝ)^2 at hn
  linarith

/-- 3.1-4. Adding one to the exponent multiplies the cost by exactly two. -/
theorem pow_succ_bigO : BigO (fun n => (2 : ℝ)^(n+1)) (fun n => (2 : ℝ)^n) := by
  refine ⟨2, by norm_num, Eventually.of_forall fun n => ⟨by positivity, ?_⟩⟩
  dsimp only
  rw [pow_succ, mul_comm]

theorem pow_double_not_bigO : ¬ BigO (fun n => (2 : ℝ)^(2*n)) (fun n => (2 : ℝ)^n) := by
  rintro ⟨c, _, H⟩
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn, hlt⟩ := (H.and (h.eventually (eventually_gt_atTop c))).exists
  have hle := hn.2
  dsimp only at hle
  rw [two_mul, pow_add] at hle
  exact not_le_of_gt hlt (le_of_mul_le_mul_right hle (by positivity))

/-- 3.1-6. A family of running times has actual extrema on each input size. -/
structure Extremes {I : ℕ → Type*} (T : (n : ℕ) → I n → ℝ) (best worst : ℕ → ℝ) : Prop where
  lower : ∀ n x, best n ≤ T n x
  upper : ∀ n x, T n x ≤ worst n
  best_attained : ∀ n, ∃ x, T n x = best n
  worst_attained : ∀ n, ∃ x, T n x = worst n

/-- The constants and the threshold are uniform over all inputs of size n. -/
def UniformTheta {I : ℕ → Type*} (T : (n : ℕ) → I n → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ n in atTop, ∀ x, 0 ≤ a * g n ∧ a * g n ≤ T n x ∧ T n x ≤ b * g n

theorem uniformTheta_iff {I : ℕ → Type*} {T : (n : ℕ) → I n → ℝ} {best worst : ℕ → ℝ}
    (h : Extremes T best worst) :
    UniformTheta T g ↔ BigO worst g ∧ BigOmega best g := by
  constructor
  · rintro ⟨a, b, ha, hb, H⟩
    refine ⟨⟨b, hb, ?_⟩, ⟨a, ha, ?_⟩⟩
    · filter_upwards [H] with n hn
      obtain ⟨x, hx⟩ := h.worst_attained n
      rw [← hx]
      exact ⟨(hn x).1.trans (hn x).2.1, (hn x).2.2⟩
    · filter_upwards [H] with n hn
      obtain ⟨x, hx⟩ := h.best_attained n
      rw [← hx]
      exact ⟨(hn x).1, (hn x).2.1⟩
  · rintro ⟨⟨b, hb, H⟩, ⟨a, ha, K⟩⟩
    refine ⟨a, b, ha, hb, ?_⟩
    filter_upwards [H, K] with n p q x
    exact ⟨q.1, q.2.trans (h.lower n x), (h.upper n x).trans p.2⟩

/-- 3.1-7. The same positive constant cannot give both strict inequalities. -/
theorem little_disjoint : {h | LittleO h g} ∩ {h | LittleOmega h g} = ∅ := by
  apply Set.eq_empty_of_subset_empty
  rintro h ⟨p, q⟩
  obtain ⟨_, a, b⟩ := ((p 1 one_pos).and (q 1 one_pos)).exists
  exact False.elim <| not_le_of_gt a.2 b.2.le

/-- 3.1-8. Either coordinate beyond its threshold suffices. -/
def Beyond (P : ℕ → ℕ → Prop) : Prop :=
  ∃ n₀ m₀ : ℕ, 0 < n₀ ∧ 0 < m₀ ∧ ∀ n m, n₀ ≤ n ∨ m₀ ≤ m → P n m

def BigO₂ (f g : ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Beyond fun n m => 0 ≤ f n m ∧ f n m ≤ c * g n m

def BigOmega₂ (f g : ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Beyond fun n m => 0 ≤ c * g n m ∧ c * g n m ≤ f n m

def BigTheta₂ (f g : ℕ → ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Beyond fun n m =>
    0 ≤ a * g n m ∧ a * g n m ≤ f n m ∧ f n m ≤ b * g n m

theorem bigTheta₂_iff {f g : ℕ → ℕ → ℝ} : BigTheta₂ f g ↔ BigO₂ f g ∧ BigOmega₂ f g := by
  constructor
  · rintro ⟨a, b, ha, hb, i, j, hi, hj, H⟩
    refine ⟨⟨b, hb, i, j, hi, hj, ?_⟩, ⟨a, ha, i, j, hi, hj, ?_⟩⟩
    · intro n m h
      obtain ⟨p, q, r⟩ := H n m h
      exact ⟨p.trans q, r⟩
    · intro n m h
      exact ⟨(H n m h).1, (H n m h).2.1⟩
  · rintro ⟨⟨b, hb, i, j, hi, hj, H⟩, ⟨a, ha, k, l, _, _, K⟩⟩
    refine ⟨a, b, ha, hb, max i k, max j l, lt_max_of_lt_left hi, lt_max_of_lt_left hj, ?_⟩
    intro n m h
    obtain ⟨p, q⟩ := K n m (h.imp (fun t => (max_le_iff.mp t).2) (fun t => (max_le_iff.mp t).2))
    exact ⟨p, q, (H n m (h.imp (fun t => (max_le_iff.mp t).1) (fun t => (max_le_iff.mp t).1))).2⟩

/-! ### Worked examples -/

/-- The comparison motivating the chapter. The leading constants of both
algorithms can be arbitrary. The strict inequality holds at every large size. -/
theorem merge_beats_insertion
    (merge : BigO f (fun n => (n : ℝ) * Real.logb 2 n))
    (insertion : BigOmega g (fun n => (n : ℝ)^2)) :
    LittleO f g ∧ ∀ᶠ n in atTop, f n < g n := by
  have lg : Real.logb 2 =o[atTop] (id : ℝ → ℝ) := by
    change (fun x : ℝ => Real.log x / Real.log 2) =o[atTop] (id : ℝ → ℝ)
    simpa only [div_eq_inv_mul] using
      (Real.isLittleO_log_id_atTop.const_mul_left (Real.log 2)⁻¹)
  have h : (fun n : ℕ => (n : ℝ) * Real.logb 2 n) =o[atTop] (fun n => (n : ℝ)^2) := by
    simpa only [sq, Function.comp_apply, id_eq] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO
        (lg.comp_tendsto tendsto_natCast_atTop_atTop)
  have hf : ∀ᶠ n in atTop, 0 ≤ f n := merge.choose_spec.2.mono fun _ p => p.1
  have hg : ∀ᶠ n in atTop, 0 < g n := by
    obtain ⟨a, ha, H⟩ := insertion
    filter_upwards [H, eventually_gt_atTop 0] with n p hn
    exact lt_of_lt_of_le (by positivity) p.2
  have hm : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * Real.logb 2 n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
  have hi : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have lt := (LittleO.iff_isLittleO hf hg).mpr
    ((((BigO.iff_isBigO hf hm).mp merge).trans_isLittleO h).trans_isBigO
      ((BigO.iff_isBigO hi (hg.mono fun _ p => p.le)).mp (bigO_iff_bigOmega.mpr insertion)))
  exact ⟨lt, (lt 1 one_pos).mono fun _ p => by simpa only [one_mul] using p.2⟩

/-- The concrete witness on page 46. -/
theorem half_square_minus_three :
    BigTheta (fun n => (1/2 : ℝ) * n^2 - 3*n) (fun n => (n : ℝ)^2) := by
  refine ⟨1/14, 1/2, by norm_num, by norm_num, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (7 : ℝ))] with n h
  change 7 ≤ (n : ℝ) at h
  exact ⟨by positivity, by nlinarith, by linarith⟩

theorem six_cubic_not_theta :
    ¬ BigTheta (fun n => 6 * (n : ℝ)^3) (fun n => (n : ℝ)^2) := by
  intro H
  obtain ⟨c, hc, h⟩ := (bigTheta_iff.mp H).1
  obtain ⟨n, hn, hlt⟩ :=
    (h.and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c / 6)))).exists
  change c / 6 < (n : ℝ) at hlt
  have hpos : 0 < (n : ℝ) := by linarith
  have hbig := mul_lt_mul_of_pos_right (show c < 6 * (n : ℝ) by linarith) (pow_pos hpos 2)
  have hsmall := hn.2
  dsimp only at hsmall
  linarith

/-- The stated threshold ensures that the linear and constant terms consume
at most 1/2 and 1/4 of the leading term, respectively. -/
theorem quadratic_theta (a b c : ℝ) (ha : 0 < a) :
    BigTheta (fun n => a * n^2 + b * n + c) (fun n => (n : ℝ)^2) := by
  refine ⟨a/4, 7*a/4, by positivity, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * max (|b|/a) (Real.sqrt (|c|/a))))] with n hn
  have hb : |b| / a ≤ (n : ℝ) / 2 := by linarith [le_max_left (|b|/a) (Real.sqrt (|c|/a))]
  have hc : Real.sqrt (|c|/a) ≤ (n : ℝ) / 2 := by
    linarith [le_max_right (|b|/a) (Real.sqrt (|c|/a))]
  have hb' := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hb) (Nat.cast_nonneg n)
  have hc' := (div_le_iff₀ ha).mp (Real.sqrt_le_iff.mp hc).2
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hb'
  exact ⟨by positivity, by linarith [neg_le_abs (b * n), neg_le_abs c],
    by linarith [le_abs_self (b * n), le_abs_self c]⟩

theorem linear_bigO_quadratic (a b : ℝ) (ha : 0 < a) :
    BigO (fun n => a * n + b) (fun n => (n : ℝ)^2) := by
  refine ⟨a + |b|, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 1 (-b/a)))]
    with n hn
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  exact ⟨by linarith [(div_le_iff₀ ha).mp h₂],
    by linarith [mul_le_mul_of_nonneg_left hsq ha.le,
      mul_le_mul_of_nonneg_left (h₁.trans hsq) (abs_nonneg b), le_abs_self b]⟩

/-- Anonymous functions on the right of an equation are existential. -/
theorem anonymous_right :
    ∃ h : ℕ → ℝ, BigTheta h (fun n => (n : ℝ)) ∧
      ∀ n : ℕ, 2 * (n : ℝ)^2 + 3*n + 1 = 2 * (n : ℝ)^2 + h n := by
  refine ⟨fun n => 3*n+1, ⟨3, 4, by norm_num, by norm_num, ?_⟩, fun n => by ring⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n h
  exact ⟨by positivity, by linarith, by linarith⟩

/-- Anonymous functions on the left are universal. -/
theorem anonymous_left (h : BigTheta f (fun n => (n : ℝ))) :
    ∃ k : ℕ → ℝ, BigTheta k (fun n => (n : ℝ)^2) ∧
      ∀ n : ℕ, 2 * (n : ℝ)^2 + f n = k n := by
  obtain ⟨b, hb, H⟩ := (bigTheta_iff.mp h).1
  refine ⟨fun n => 2 * (n : ℝ)^2 + f n, ⟨2, 2+b, by norm_num, by positivity, ?_⟩, fun _ => rfl⟩
  filter_upwards [H, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with n p h₁
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  exact ⟨by positivity, le_add_of_nonneg_right p.1,
    by linarith [p.2, mul_le_mul_of_nonneg_left hsq hb.le]⟩

theorem twice_linear_little :
    LittleO (fun n => 2 * (n : ℝ)) (fun n => (n : ℝ)^2) := by
  intro c hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/c))] with n h
  have h₁ : 0 < (n : ℝ) := (by positivity : 0 < 2/c).trans h
  exact ⟨by positivity, by linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp h) h₁]⟩

theorem twice_square_not_little :
    ¬ LittleO (fun n => 2 * (n : ℝ)^2) (fun n => (n : ℝ)^2) := by
  intro h
  obtain ⟨n, _, hn⟩ := (h 2 (by norm_num)).exists
  exact lt_irrefl _ hn

theorem half_square_littleOmega :
    LittleOmega (fun n => (n : ℝ)^2 / 2) (fun n => (n : ℝ)) := by
  intro c hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*c))] with n h
  have h₁ : 0 < (n : ℝ) := (by positivity : 0 < 2*c).trans h
  exact ⟨by positivity, by linarith [mul_lt_mul_of_pos_right h h₁]⟩

theorem half_square_not_littleOmega :
    ¬ LittleOmega (fun n => (n : ℝ)^2 / 2) (fun n => (n : ℝ)^2) := by
  intro h
  obtain ⟨n, _, hn⟩ := (h (1/2) (by norm_num)).exists
  dsimp only at hn
  linarith

/-- For nonnegative costs, the worst case and the best case characterize
the uniform upper and lower bounds separately (pp. 48–49). -/
theorem extrema_bounds {I : ℕ → Type*} {T : (n : ℕ) → I n → ℝ} {best worst : ℕ → ℝ}
    (h : Extremes T best worst) (ht : ∀ n x, 0 ≤ T n x) :
    (BigO worst g ↔ ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ x, T n x ≤ b * g n) ∧
    (BigOmega best g ↔ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ x, 0 ≤ a * g n ∧ a * g n ≤ T n x) := by
  constructor <;> constructor <;> rintro ⟨c, hc, H⟩ <;> refine ⟨c, hc, ?_⟩
  · exact H.mono fun n hn x => (h.upper n x).trans hn.2
  · filter_upwards [H] with n hn
    obtain ⟨x, hx⟩ := h.worst_attained n
    rw [← hx]
    exact ⟨ht n x, hn x⟩
  · exact H.mono fun n hn x => ⟨hn.1, hn.2.trans (h.lower n x)⟩
  · filter_upwards [H] with n hn
    obtain ⟨x, hx⟩ := h.best_attained n
    rw [← hx]
    exact hn x

/-- The sum on pp. 49–50 uses one anonymous cost for every index. Its
finite initial segment can be covered by enlarging a single constant. -/
theorem sum_linear_costs (hf : ∀ i, 0 ≤ f i) (h : BigO f (fun n => (n : ℝ))) :
    BigO (fun n => ∑ i ∈ Finset.range n, f (i+1)) (fun n => (n : ℝ)^2) := by
  obtain ⟨c, hc, H⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp H
  let s := ∑ i ∈ Finset.range N, f i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hf i
  refine ⟨c+s, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  refine ⟨Finset.sum_nonneg fun i _ => hf _, ?_⟩
  have bound : ∀ i ∈ Finset.range n, f (i+1) ≤ (c+s) * n := by
    intro i hi
    have hi' : (i+1 : ℕ) ≤ n := Finset.mem_range.mp hi
    rcases le_or_gt N (i+1) with ht|ht
    · exact (hN (i+1) ht).2.trans (mul_le_mul (le_add_of_nonneg_right hs)
        (Nat.cast_le.mpr hi') (Nat.cast_nonneg _) (by positivity))
    · have hsmall : f (i+1) ≤ s :=
        Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_range.mpr ht)
      exact hsmall.trans ((le_add_of_nonneg_left hc.le).trans (le_mul_of_one_le_right
        (by positivity) hn))
  refine (Finset.sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end CLRS.Growth
