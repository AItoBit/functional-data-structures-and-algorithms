import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Recurrences with non-geometric tolls

Problems 4-1(g) and 4-3(b,d–j). A comparison function is checked by computing
its increment across one recursive call. An eventual recurrence permits any
finite set of base cases. Positive costs on a tail suffice.
-/
noncomputable section
namespace CLRS.Divide.Examples
open Real Asymptotics Filter

private theorem castTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem lnTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp castTop

private theorem finiteBound (u : ℕ → ℝ) (N : ℕ) :
    ∃ B, ∀ n ≤ N, u n ≤ B := by
  obtain ⟨i, _, h⟩ := (Finset.range (N+1)).exists_max_image u (by simp)
  exact ⟨u i, fun n hn => h n (Finset.mem_range.mpr (by omega))⟩

/-- Substitution with an arbitrary finite initial segment. -/
private theorem compare {q : ℕ → ℕ} {u v : ℕ → ℝ} {a D : ℝ}
    (hu : ∀ᶠ n in atTop, 0 < u n) (hv : ∀ᶠ n in atTop, 0 < v n)
    (hq : Tendsto q atTop atTop) (ha : 0 ≤ a)
    (step : ∀ᶠ n in atTop, q n < n ∧ 0 ≤ v n - a * v (q n) ∧
      u n - a * u (q n) ≤ D * (v n - a * v (q n))) : u =O[atTop] v := by
  obtain ⟨N,hN⟩ := (hu.and hv).exists_forall_of_atTop
  obtain ⟨M,hM⟩ := (step.and (hq.eventually_ge_atTop N)).exists_forall_of_atTop
  obtain ⟨B,hB⟩ := finiteBound (fun n => u n / v n) M
  let C := max B D
  have main (n : ℕ) : N ≤ n → u n ≤ C * v n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases le_total n M with h | h
      · exact (div_le_iff₀ (hN n hn).2).mp ((hB n h).trans (le_max_left _ _))
      obtain ⟨⟨hlt,hs,hh⟩,hqn⟩ := hM n h
      have h₁ := mul_le_mul_of_nonneg_left (ih _ hlt hqn) ha
      have h₂ := hh.trans (mul_le_mul_of_nonneg_right (show D ≤ C from le_max_right _ _) hs)
      linarith
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (hN n hn).1.le, Real.norm_of_nonneg (hN n hn).2.le]
  exact main n hn

/-- If the comparison increment is between positive constant multiples of
the toll, the running time has exactly the order of the comparison. -/
theorem by_increment {q : ℕ → ℕ} {T p f : ℕ → ℝ} {a l u : ℝ}
    (hT : ∀ᶠ n in atTop, 0 < T n) (hp : ∀ᶠ n in atTop, 0 < p n)
    (hq : Tendsto q atTop atTop) (ha : 0 ≤ a) (hl : 0 < l)
    (recurrence : ∀ᶠ n in atTop, T n = a * T (q n) + f n)
    (gap : ∀ᶠ n in atTop, q n < n ∧ 0 ≤ f n ∧
      l * f n ≤ p n - a * p (q n) ∧ p n - a * p (q n) ≤ u * f n) :
    T =Θ[atTop] p := by
  constructor
  · apply compare (D := l⁻¹) hT hp hq ha
    filter_upwards [gap, recurrence] with n g e
    rw [e, add_sub_cancel_left]
    exact ⟨g.1, (mul_nonneg hl.le g.2.1).trans g.2.2.1, (le_inv_mul_iff₀ hl).mpr g.2.2.1⟩
  · apply compare (D := u) hp hT hq ha
    filter_upwards [gap, recurrence] with n g e
    rw [e, add_sub_cancel_left]
    exact ⟨g.1, g.2.1, g.2.2.2⟩

private theorem subTop (d : ℕ) : Tendsto (fun n : ℕ => n - d) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (k + d)] with n hn
  omega

/-- Problem 4-1(g). The two parity chains are covered by one induction. -/
theorem decrement_square {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = T (n-2) + (n : ℝ)^2) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ)^3) := by
  refine by_increment (f := fun n => (n : ℝ)^2) (l := 2) (u := 6) (a := 1)
    hT ?_ (subTop 2) zero_le_one (by norm_num) (by simpa using h) ?_
  · filter_upwards [castTop.eventually_gt_atTop 0] with n hn
    positivity
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub hn, Nat.cast_ofNat, one_mul]
  exact ⟨by omega, sq_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0:ℝ) ≤ n-1 by linarith)], by linarith⟩

/-- A finite-difference form of the standard log inequalities. -/
private theorem logGap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) / x ≤ log x - log y ∧ log x - log y ≤ (x - y) / y := by
  have lo := log_le_sub_one_of_pos (div_pos hy hx)
  have hi := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at lo
  rw [log_div hx.ne' hy.ne'] at hi
  rw [sub_div, div_self hx.ne', sub_div, div_self hy.ne']
  constructor <;> linarith

/-- Problem 4-3(g), including arbitrary positive boundary costs. -/
theorem harmonic {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = T (n-1) + 1 / (n : ℝ)) :
    T =Θ[atTop] (fun n : ℕ => log n) := by
  refine by_increment (f := fun n => 1 / (n : ℝ)) (l := 1) (u := 2) (a := 1)
    hT (lnTop.eventually_gt_atTop 0) (subTop 1) zero_le_one one_pos (by simpa using h) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hy : (0 : ℝ) < n-1 := by linarith
  have g := logGap hp hy
  rw [sub_sub_cancel] at g
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, one_mul, one_mul]
  refine ⟨by omega, by positivity, g.1, g.2.trans ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hy hp]
  linarith

/-- Problem 4-3(h). Adding lg n at each decrement costs Θ(n log n). -/
theorem sum_log {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = T (n-1) + logb 2 n) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) * log n) := by
  have hb : (0:ℝ) < log 2 := log_pos (by norm_num)
  refine by_increment (f := fun n => logb 2 n) (l := log 2) (u := 2 * log 2) (a := 1)
    hT ?_ (subTop 1) zero_le_one hb (by simpa using h) ?_
  · filter_upwards [castTop.eventually_gt_atTop 0, lnTop.eventually_gt_atTop 0] with n hn hl
    positivity
  filter_upwards [eventually_ge_atTop 2, lnTop.eventually_ge_atTop 1] with n hn hl
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hy : (0 : ℝ) < n-1 := by linarith
  have g := logGap hp hy
  rw [sub_sub_cancel] at g
  have hg := (le_div_iff₀ hy).mp g.2
  have hlo := mul_nonneg hy.le ((one_div_pos.mpr hp).le.trans g.1)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, one_mul, logb,
    mul_assoc (2 : ℝ), mul_div_cancel₀ _ hb.ne']
  exact ⟨by omega, div_nonneg (zero_le_one.trans hl) hb.le, by linarith, by linarith⟩

/-- Problem 4-3(i). The loss from the changing log denominator is at most
half the positive increment once ln(n-2) ≥ 2. -/
theorem reciprocal_log {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = T (n-2) + 1 / logb 2 n) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) / log n) := by
  have hb : (0:ℝ) < log 2 := log_pos (by norm_num)
  refine by_increment (f := fun n => 1 / logb 2 n) (l := 1 / log 2) (u := 2 / log 2) (a := 1)
    hT ?_ (subTop 2) zero_le_one (by positivity) (by simpa using h) ?_
  · filter_upwards [castTop.eventually_gt_atTop 0, lnTop.eventually_gt_atTop 0] with n hn hl
    positivity
  filter_upwards [eventually_gt_atTop 2, lnTop.eventually_gt_atTop 0,
    (lnTop.comp (subTop 2)).eventually_ge_atTop 2] with n hn hl hly
  let y := ((n-2 : ℕ) : ℝ)
  change 2 ≤ log y at hly
  have hp : (0 : ℝ) < n := by positivity
  have hy : 0 < y := by unfold y; exact_mod_cast (show 0 < n-2 by omega)
  have hxy : (n : ℝ) - y = 2 := by unfold y; rw [Nat.cast_sub hn.le]; push_cast; ring
  have g := logGap hp hy
  rw [hxy] at g
  have hu := (le_div_iff₀ hy).mp g.2
  have hd := mul_nonneg hy.le ((div_pos (by norm_num) hp).le.trans g.1)
  have hly' : 0 < log y := by linarith
  change _ ∧ _ ∧ _ ≤ (n:ℝ) / log n - 1 * (y / log y) ∧ (n:ℝ) / log n - 1 * (y / log y) ≤ _
  rw [one_mul, logb, one_div (log _ / log _), inv_div,
    div_mul_div_cancel₀ hb.ne', div_mul_div_cancel₀ hb.ne']
  refine ⟨by omega, by positivity, ?_, ?_⟩
  · rw [div_sub_div _ _ hl.ne' hly'.ne', div_le_div_iff₀ hl (mul_pos hl hly')]
    rw [one_mul, mul_comm (log (n:ℝ)) (log y)]
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith [congrArg (fun z : ℝ => z * log y) hxy]
  · rw [div_sub_div _ _ hl.ne' hly'.ne', div_le_div_iff₀ (mul_pos hl hly') hl]
    rw [mul_comm (log (n:ℝ)) (log y), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith [congrArg (fun z : ℝ => z * log y) hxy]

/-- Problem 4-3(f). The three fractions total 7/8. The toll therefore
fits the slack in an upper coefficient of at least eight. -/
theorem uneven {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = T (n/2) + T (n/4) + T (n/8) + (n : ℝ)) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨N,hN⟩ := (hT.and (h.and (eventually_gt_atTop 0))).exists_forall_of_atTop
  obtain ⟨B,hB⟩ := finiteBound (fun n => T n / (n:ℝ)) (8*N)
  let C := max B 8
  have hc : 8 ≤ C := le_max_right _ _
  have estimate (n : ℕ) : N ≤ n → T n ≤ C * n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain ⟨_, he, hn'⟩ := hN n hn
      rcases le_total n (8*N) with small | big
      · exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp ((hB n small).trans (le_max_left _ _))
      have hsum : 8 * (((n / 2 : ℕ) : ℝ) + ((n / 4 : ℕ) : ℝ) + ((n / 8 : ℕ) : ℝ)) ≤ 7 * n := by
        exact_mod_cast (show 8 * (n / 2 + n / 4 + n / 8) ≤ 7 * n by omega)
      have hmul := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ C by linarith)
      have hmul' := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)
      rw [he]
      linarith [ih (n/2) (by omega) (by omega), ih (n/4) (by omega) (by omega),
        ih (n/8) (by omega) (by omega)]
  constructor
  · apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (hN n hn).1.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact estimate n hn
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (8*N)] with n hn
    obtain ⟨hp, he, _⟩ := hN n (by omega)
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul, he]
    linarith [(hN (n/2) (by omega)).1, (hN (n/4) (by omega)).1, (hN (n/8) (by omega)).1]

private theorem root_shift {x : ℝ} (hx : 2 ≤ x) :
    logb 2 (logb 2 (√x)) = logb 2 (logb 2 x) - 1 := by
  have h : logb 2 (√x) = logb 2 x / 2 := by
    rw [logb, logb, log_sqrt (by linarith)]; ring
  have hlg := logb_pos (by norm_num : (1:ℝ) < 2) (show 1 < x by linarith)
  rw [h, Real.logb_div hlg.ne' (by norm_num), logb_self_eq_one (by norm_num)]

/-- Problem 4-3(j). Divide by the original size and apply x ↦ √x.
The normalized cost differs from lg lg x by a bounded amount. The bound
uses the constant base case on the interval [2,4]. -/
theorem root_error {T : ℝ → ℝ} {C : ℝ}
    (base : ∀ x, 2 ≤ x → x ≤ 4 → T x = C)
    (step : ∀ x, 4 < x → T x = √x * T (√x) + x)
    (x : ℝ) (hx : 2 ≤ x) :
    |T x / x - logb 2 (logb 2 x)| ≤ |C| + 1 := by
  suffices ∀ (k : ℕ) (y : ℝ), 2 ≤ y → logb 2 (logb 2 y) ≤ (k:ℝ) →
      |T y / y - logb 2 (logb 2 y)| ≤ |C| + 1 from this _ x hx (Nat.le_ceil _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy hk
    have hy' : 0 < y := by linarith
    have h2 : (1 : ℝ) < 2 := by norm_num
    have v : logb 2 4 = 2 := by
      rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, logb_pow, logb_self_eq_one h2]
      norm_num
    have hlg : 1 ≤ logb 2 y := by
      simpa only [logb_self_eq_one h2] using logb_le_logb_of_le h2 (by norm_num) hy
    rcases le_or_gt y 4 with h | h
    · have hlo := logb_nonneg h2 hlg
      have hhi : logb 2 (logb 2 y) ≤ 1 := by
        have hyl : logb 2 y ≤ 2 := (logb_le_logb_of_le h2 hy' h).trans_eq v
        exact (logb_le_logb_of_le h2 (by linarith) hyl).trans_eq (logb_self_eq_one h2)
      rw [base y hy h]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hy']
        exact div_le_self (abs_nonneg _) (by linarith)
      · rwa [abs_of_nonneg hlo]
    · have hs : 2 < √y := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      have hsp : 0 < √y := by positivity
      have hr := root_shift hy
      have h0 := logb_nonneg h2 ((logb_self_eq_one h2).symm.le.trans
        (logb_le_logb_of_le h2 (by norm_num) hs.le))
      have hk0 : 1 ≤ k := by
        have h1 : (1:ℝ) ≤ k := by linarith
        exact_mod_cast h1
      have hp := ih (k-1) (by omega) (√y) hs.le (by rw [Nat.cast_sub hk0, Nat.cast_one]; linarith)
      rw [step y h]
      have he : (√y * T (√y) + y) / y = T (√y) / √y + 1 := by
        rw [add_div, div_self hy'.ne']
        congr 1
        rw [div_eq_div_iff hy'.ne' hsp.ne']
        nlinarith [congrArg (fun t : ℝ => t * T (√y)) (sq_sqrt hy'.le)]
      rw [he, show T (√y) / √y + 1 - logb 2 (logb 2 y) = T (√y) / √y - logb 2 (logb 2 (√y)) by linarith]
      exact hp

theorem root_theta {T : ℝ → ℝ} {C : ℝ}
    (base : ∀ x, 2 ≤ x → x ≤ 4 → T x = C)
    (step : ∀ x, 4 < x → T x = √x * T (√x) + x) :
    T =Θ[atTop] (fun x : ℝ => x * logb 2 (logb 2 x)) := by
  have lt := tendsto_logb_atTop (by norm_num : (1:ℝ)<2)
  have tail : ∀ᶠ x in atTop, 0 ≤ T x ∧ 0 ≤ x * logb 2 (logb 2 x) ∧
      T x ≤ 2 * (x * logb 2 (logb 2 x)) ∧ x * logb 2 (logb 2 x) ≤ 2 * T x := by
    filter_upwards [eventually_ge_atTop 2, (lt.comp lt).eventually_ge_atTop (2 * (|C|+1))] with x hx hl
    change 2 * (|C|+1) ≤ logb 2 (logb 2 x) at hl
    have hp : 0 < x := by linarith
    obtain ⟨h₁,h₂⟩ := abs_le.mp (root_error base step x hx)
    have hlow : logb 2 (logb 2 x) / 2 ≤ T x / x := by linarith
    have hupp : T x / x ≤ 2 * logb 2 (logb 2 x) := by linarith [abs_nonneg C]
    have hpos : 0 ≤ x * logb 2 (logb 2 x) := mul_nonneg hp.le (by linarith [abs_nonneg C])
    have lo := (le_div_iff₀ hp).mp hlow
    have hi := (div_le_iff₀ hp).mp hupp
    exact ⟨by linarith, hpos, by linarith, by linarith⟩
  constructor <;> apply IsBigO.of_bound 2 <;> filter_upwards [tail] with x hx <;>
    rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hx.2.1]
  · exact hx.2.2.1
  · exact hx.2.2.2

private theorem scaledTop (b t : ℕ) (hb : 1 < b) :
    Tendsto (fun n : ℕ => n / b - t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop ((k+t)*b)] with n hn
  have := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hn
  omega

/-- Rounding and a fixed translation change the total child size by a
bounded amount. The ratio of parent to child stays between b and 2b. -/
private theorem child_gaps (b t : ℕ) (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, let x := (n : ℝ); let y := ((n/b - t : ℕ) : ℝ)
      n / b - t < n ∧ 0 < y ∧
      0 ≤ x - b*y ∧ x - b*y ≤ b * ((t : ℝ)+1) ∧
      log b ≤ log x - log y ∧ log x - log y ≤ log (2 * b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  filter_upwards [eventually_gt_atTop 0, (scaledTop b t hb).eventually_ge_atTop (t+1)] with n hn hm
  let y := ((n/b - t : ℕ) : ℝ)
  have hy : (t:ℝ)+1 ≤ y := by unfold y; exact_mod_cast hm
  have hpy : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hq : t ≤ n/b := by omega
  have he : (n : ℝ) = b * y + (b : ℝ) * t + (n % b : ℕ) := by
    unfold y
    rw [Nat.cast_sub hq]
    have : (b:ℝ) * ((n / b : ℕ) : ℝ) + (n % b : ℕ) = n := by exact_mod_cast Nat.div_add_mod n b
    linarith
  have hr : ((n % b : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt n (by omega : 0 < b)
  have lo : 0 ≤ (n:ℝ) - b*y := by
    linarith [show (0:ℝ) ≤ b * (t:ℝ) + (n % b : ℕ) by positivity]
  have hi : (n:ℝ) - b*y ≤ b * ((t:ℝ)+1) := by linarith
  have hxn : (0:ℝ) < n := by positivity
  refine ⟨(Nat.sub_le _ _).trans_lt (Nat.div_lt_self hn hb), hpy, lo, hi, ?_, ?_⟩
  · rw [← log_div hxn.ne' hpy.ne']
    exact log_le_log hb' ((le_div_iff₀ hpy).mpr (by linarith))
  · rw [← log_div hxn.ne' hpy.ne']
    exact log_le_log (div_pos hxn hpy)
      ((div_le_iff₀ hpy).mpr (by linarith [mul_le_mul_of_nonneg_left hy hb'.le]))

/-- Problem 4-3(d). The constant shift survives integer rounding. -/
theorem shiftedThirds {T : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = 3 * T (n/3 - 2) + (n : ℝ)/2) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) * log n) := by
  refine by_increment (f := fun n => (n : ℝ) / 2) (l := 2 * log 3)
    (u := 2 * (log 6 + 9)) (a := 3) hT ?_ (scaledTop 3 2 (by decide)) (by norm_num)
    (mul_pos two_pos (log_pos (by norm_num))) h ?_
  · filter_upwards [castTop.eventually_gt_atTop 0, lnTop.eventually_gt_atTop 0] with n hn hl
    positivity
  filter_upwards [child_gaps 3 2 (by decide)] with n hn
  norm_num only [Nat.cast_ofNat, show (2:ℝ) * 3 = 6 by norm_num, show (3:ℝ) * (2+1) = 9 by norm_num] at hn
  obtain ⟨h0,hy,hlo,hhi,h₁,h₂⟩ := hn
  have hx := Nat.cast_nonneg (α := ℝ) n
  let y := ((n/3-2 : ℕ) : ℝ)
  have hly := log_natCast_nonneg (n/3-2)
  have hly' : log y ≤ (n:ℝ) := (log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast h0.le)
  have t := mul_le_mul hhi hly' hly (by norm_num)
  exact ⟨h0, by positivity, by linarith [mul_nonneg hlo hly, mul_le_mul_of_nonneg_left h₁ hx],
    by linarith [mul_le_mul_of_nonneg_left h₂ hx]⟩

/-- Problems 4-3(b,e). Both b = 3 and b = 2 are instances. The proof
covers all natural sizes, with a floor division at every call. -/
theorem harmonicLevels {T : ℕ → ℝ} (b : ℕ) (hb : 1 < b)
    (hT : ∀ᶠ n in atTop, 0 < T n)
    (h : ∀ᶠ n in atTop, T n = b * T (n/b) + (n : ℝ) / logb 2 n) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) * log (log n)) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hp := zero_lt_one.trans hb'
  have hl₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hq : Tendsto (fun n : ℕ => n / b) atTop atTop := by simpa using scaledTop b 0 hb
  refine by_increment (f := fun n => (n:ℝ) / logb 2 n) (l := log b / log 2)
    (u := (2 * log (2*b) + b) / log 2) (a := b) hT ?_ hq hp.le
    (div_pos (log_pos hb') hl₂) h ?_
  · filter_upwards [castTop.eventually_gt_atTop 0, (tendsto_log_atTop.comp lnTop).eventually_gt_atTop 0]
      with n hn hl
    exact mul_pos hn hl
  have hs : (fun n : ℕ => log n ^ 2) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 one_pos).comp_tendsto castTop
  filter_upwards [child_gaps b 0 hb, (lnTop.comp hq).eventually_ge_atTop 1,
    lnTop.eventually_ge_atTop (2 * log (2*b)), hs.bound one_pos,
    lnTop.eventually_gt_atTop 0] with n hn hy hbig hsmall hl
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add, mul_one] at hn
  obtain ⟨h0, _, hlo, hhi, h₁, h₂⟩ := hn
  let x := (n : ℝ)
  let y := ((n/b : ℕ) : ℝ)
  change 1 ≤ log y at hy
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hly := zero_lt_one.trans_le hy
  have g := logGap hl hly
  have g₁ := (div_le_iff₀ hl).mp g.1
  have g₂ := (le_div_iff₀ hly).mp g.2
  have gl : 0 ≤ log (log x) - log (log y) :=
    sub_nonneg.mpr (log_le_log hly (by linarith [log_pos hb']))
  have gu : (log (log x) - log (log y)) * log x ≤ 2 * log (2*b) := by
    have hu : log x ≤ 2 * log y := by linarith
    linarith [mul_le_mul_of_nonneg_left hu gl]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hx, one_mul] at hsmall
  have hyx : log y ≤ log x := by linarith [log_pos hb']
  have rest : (x-b*y) * log (log y) * log x ≤ b*x := by
    have hh := mul_le_mul hhi ((log_le_self hly.le).trans hyx) (log_nonneg hy) hp.le
    linarith [mul_le_mul_of_nonneg_right hh hl.le, mul_le_mul_of_nonneg_left hsmall hp.le]
  have identity (k : ℝ) : k / log 2 * (x / logb 2 x) = k*x / log x := by
    rw [logb, div_div_eq_mul_div]
    field_simp; ring
  refine ⟨h0, div_nonneg hx (div_nonneg hl.le hl₂.le), ?_, ?_⟩
  · rw [identity, div_le_iff₀ hl]
    have r := mul_nonneg (mul_nonneg hlo (log_nonneg hy)) hl.le
    linarith [mul_le_mul_of_nonneg_left (h₁.trans g₁) hx]
  · rw [identity, le_div_iff₀ hl]
    linarith [mul_le_mul_of_nonneg_left gu hx]

end CLRS.Divide.Examples
