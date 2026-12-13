import Divide.Examples

/-!
# Recursion-tree estimates and substitution checks

Each complete level has a number of nodes, a subproblem size and an
aggregate toll. The asymmetric example with a decrement and a halving
uses a separate depth bound inside each dyadic interval.
-/
open Real Filter Asymptotics
namespace CLRS.Divide.Trees

/-- Figure 4.5. At level i there are 3^i nodes of size x/4^i. -/
theorem quarter_level (c x : ℝ) (i : ℕ) :
    3^i * (c * (x / 4^i)^2) = (3/16:ℝ)^i * c * x^2 := by
  rw [div_pow, div_pow, ← pow_mul, mul_comm i 2, pow_mul]
  norm_num
  ring

theorem quarter_series (k : ℕ) :
    (∑ i ∈ Finset.range k, (3/16:ℝ)^i) ≤ 16/13 := by
  have h := geom_sum_mul (3/16:ℝ) k
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/16) k]

/-- The factor 16/13 from the sum also verifies the induction. -/
theorem quarter_step (T : ℕ → ℝ) {c D : ℝ} (hd : 0 ≤ D) (hc : 16/13*c ≤ D)
    (n : ℕ) (step : T n ≤ 3*T (n/4) + c*(n:ℝ)^2)
    (ih : T (n/4) ≤ D*(↑(n/4):ℝ)^2) : T n ≤ D * (n:ℝ)^2 := by
  have h : 4 * (↑(n/4):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4) ≤ n by omega)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hd
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (n:ℝ))]

/-- Full recurrence for Figure 4.5, with upper and lower linear factors
on the quadratic toll. -/
theorem quarter_quadratic (T : ℕ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hT : ∀ᶠ n in atTop, 0 < T n)
    (step : ∀ᶠ n in atTop,
      3 * T (n/4) + c*(n:ℝ)^2 ≤ T n ∧ T n ≤ 3 * T (n/4) + C*(n:ℝ)^2) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  have hq : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (4*k)] with n hn
    omega
  obtain ⟨N,hN⟩ := (step.and ((hq.eventually hT).and (eventually_ge_atTop 4))).exists_forall_of_atTop
  obtain ⟨i,_,hi⟩ := (Finset.range (N+1)).exists_max_image T (by simp)
  let D := max (T i) (16/13*C)
  have hD : 16/13*C ≤ D := le_max_right _ _
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hu (n : ℕ) (hn : 1 ≤ n) : T n ≤ D*(n:ℝ)^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n ≤ N
      · have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
        exact ((hi n (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)).trans
          (le_mul_of_one_le_right hp.le (one_le_pow₀ hm))
      obtain ⟨hs,_,h₄⟩ := hN n (by omega)
      exact quarter_step T hp.le hD n hs.2 (ih _ (by omega) (by omega))
  constructor
  · refine IsBigO.of_bound D ?_
    filter_upwards [hT, eventually_ge_atTop 1] with n hn hk
    simpa only [Real.norm_of_nonneg hn.le, Real.norm_of_nonneg (sq_nonneg _)] using hu n hk
  · refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [hT, eventually_ge_atTop N] with n hn hk
    obtain ⟨hs,hp,_⟩ := hN n hk
    change 0 < T (n/4) at hp
    rw [Real.norm_of_nonneg hn.le, Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hc]
    linarith [hs.1]

/-- Exercises 4.4-1 and 4.4-7. The cost at level i grows geometrically,
with ratio a/2 for linear work and a binary size reduction. -/
theorem binary_level (a c x : ℝ) (i : ℕ) :
    a^i * (c * (x / 2^i)) = (a/2)^i * c * x := by rw [div_pow]; ring

/-- 4.4-1. The factor 6 in the subtracted term absorbs the floor loss
for n ≥ 4. The smaller sizes belong to the initial segment. -/
theorem three_half_step (T : ℕ → ℝ) (n : ℕ) (hn : 4 ≤ n) {C : ℝ} (hc : 0 ≤ C)
    (step : T n = 3*T (n/2) + n)
    (ih : T (n/2) ≤ C * (↑(n/2):ℝ) ^ logb 2 3 - 6*(↑(n/2):ℝ)) :
    T n ≤ C * (n:ℝ)^logb 2 3 - 6*n := by
  have ha : 2 * (↑(n/2):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hb : 7 * (n:ℝ) ≤ 18 * (↑(n/2):ℝ) := by exact_mod_cast (show 7*n ≤ 18*(n/2) by omega)
  have hp := Real.rpow_le_rpow (by positivity) ha
    (logb_pos (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) < 3)).le
  rw [mul_rpow (by norm_num) (by positivity), rpow_logb (by norm_num) (by norm_num) (by norm_num)] at hp
  linarith [mul_le_mul_of_nonneg_left hp hc]

/-- 4.4-2. The root-dominated tree has level ratio one quarter. -/
theorem half_square (T : ℕ → ℝ) (n : ℕ) {D : ℝ} (hd : 4/3 ≤ D)
    (step : T n = T (n/2)+(n:ℝ)^2)
    (ih : T (n/2) ≤ D*(↑(n/2):ℝ)^2) : T n ≤ D*(n:ℝ)^2 := by
  have h : 2 * (↑(n/2):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (show 0 ≤ D by linarith)
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (n:ℝ))]

/-- 4.4-7. The geometric increase of level costs suggests quadratic growth. -/
theorem four_half_step (T : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) {c D : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ D) (step : T n ≤ 4*T (n/2)+c*n)
    (ih : T (n/2) ≤ D*(↑(n/2):ℝ)^2 - 3*c*(↑(n/2):ℝ)) :
    T n ≤ D*(n:ℝ)^2 - 3*c*n := by
  have h : 2 * (↑(n/2):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have h' : (n:ℝ) ≤ 3 * (↑(n/2):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hd
  linarith [mul_le_mul_of_nonneg_left h' hc]

/-- 4.4-3. Shift the fixed point to zero and use the binary tree again. -/
theorem plus_two_step (T : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) {D : ℝ}
    (hd : 0 ≤ D) (step : T (n+4) = 4*T ((n+4)/2+2) + ↑(n+4))
    (ih : T (n/2+4) ≤ D*(↑(n/2):ℝ)^2 - 15*(↑(n/2):ℝ)) :
    T (n+4) ≤ D*(n:ℝ)^2 - 15*n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [show (n+4)/2+2 = n/2+4 by omega, Nat.cast_add] at step
  norm_num at step
  have ht := four_half_step (fun n => T (n+4)) n hn (by norm_num : (0:ℝ) ≤ 5) hd
  norm_num at ht
  exact ht (by linarith) ih

/-- 4.4-4. Every level doubles the number of constant-cost nodes. -/
theorem decrement_double (T : ℕ → ℝ)
    (step : ∀ n : ℕ, 1 ≤ n → T (n+1) = 2*T n + 1)
    (n : ℕ) : T (n+1) + 1 = 2^n * (T 1 + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step _ (by omega), pow_succ]
    linarith

/-- 4.4-8. A chain of n/a levels with a fixed-size side child on each
level. The difference of consecutive squares is comparable to the toll. -/
theorem decrement_fixed {a : ℕ} (ha : 1 ≤ a) {c : ℝ} (hc : 0 < c) (T : ℕ → ℝ)
    (hT : ∀ᶠ n in atTop, 0 < T n) (hb : 0 ≤ T a)
    (step : ∀ᶠ n in atTop, T n = T (n-a)+T a+c*n) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hq : Tendsto (fun n : ℕ => n-a) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k+a)] with n hn
    omega
  refine Examples.by_increment (a := 1) (f := fun n => T a + c*n)
    (l := 1 / (T a + c)) (u := 2*a/c) hT ?_ hq zero_le_one (by positivity) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [step] with n hn
    linarith
  · filter_upwards [eventually_ge_atTop a] with n hn
    have hn' : (a:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub hn, one_mul]
    refine ⟨by omega, by positivity, ?_, ?_⟩
    · have h₁ : (n:ℝ) ≤ (n:ℝ)^2 - ((n:ℝ) - a)^2 := by nlinarith
      refine le_trans ?_ h₁
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hb, mul_nonneg (sq_nonneg (a:ℝ)) hc.le]

/-- For Exercise 4.4-5, strip off the long chain of decrement calls.
Every side subtree starts at size at most 2^k when n ≤ 2^(k+1). -/
private theorem chain_bound (T : ℕ → ℝ)
    (step : ∀ n : ℕ, 2 ≤ n → T n = T (n-1) + T (n/2) + n)
    (k : ℕ) {B : ℝ} (hb : (2:ℝ)^k ≤ B)
    (prev : ∀ m : ℕ, 1 ≤ m → m ≤ 2^k → T m ≤ B)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 2^(k+1)) : T n ≤ T 1 + (n:ℝ)*(3*B) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 0 ≤ B := le_trans (by positivity) hb
    simp only [Nat.cast_one, one_mul]
    linarith
  | succ n hn ih =>
    have hs : (↑(n+1) : ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hu
    rw [pow_succ] at hu hs
    have hm := prev ((n+1)/2) (by omega) (by omega)
    rw [step _ (by omega), Nat.add_sub_cancel]
    specialize ih (by omega)
    push_cast at *
    linarith

/-- The factor 4·2^(k+1) pays for both the chain and all its side subtrees.
Multiplying these factors gives a quadratic exponent in the height. -/
theorem dyadic_bound (T : ℕ → ℝ)
    (step : ∀ n : ℕ, 2 ≤ n → T n = T (n-1) + T (n/2) + n)
    {C : ℝ} (hc : 1 ≤ C) (h1 : T 1 ≤ C) (k n : ℕ)
    (hn : 1 ≤ n) (hu : n ≤ 2^k) :
    T n ≤ C*(2:ℝ)^((k:ℝ)*(k+5)/2) := by
  induction k generalizing n with
  | zero =>
    rw [show n = 1 by simpa using le_antisymm hu hn]
    simpa
  | succ k ih =>
    let e := (k:ℝ)*(k+5)/2
    let B := C * (2:ℝ)^e
    have he : (k:ℝ) ≤ e := by unfold e; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk : (2:ℝ)^k ≤ B := by
      calc
        _ = (2:ℝ)^(k:ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2:ℝ)^e := rpow_le_rpow_of_exponent_le (by norm_num) he
        _ ≤ B := le_mul_of_one_le_left (by positivity) hc
    have hb : 0 ≤ B := le_trans (by positivity) hk
    have hx : (n : ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hu
    have hpow : 1 ≤ (2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
    have h₁ := ih 1 le_rfl (one_le_pow₀ (by decide))
    change T 1 ≤ B at h₁
    have hshift : (↑(k+1):ℝ)*(↑(k+1) + 5)/2 = e + ↑(k+1) + 2 := by unfold e; push_cast; ring
    rw [hshift, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_natCast, Real.rpow_two]
    refine (chain_bound T step k hk ih n hn hu).trans ?_
    have h₂ := mul_le_mul_of_nonneg_right hx hb
    have h₃ := le_mul_of_one_le_left hb hpow
    unfold B at *
    linarith

/-- Exercise 4.4-5. A quasipolynomial upper bound for the full input range.
The exponent keeps the leading coefficient 1/2 of the squared binary log. -/
theorem mixed_upper (T : ℕ → ℝ)
    (step : ∀ n : ℕ, 2 ≤ n → T n = T (n-1) + T (n/2) + n)
    (n : ℕ) (hn : 2 ≤ n) :
    T n ≤ (1 + |T 1|) * (n:ℝ)^(logb 2 n/2 + 7) := by
  let k := ⌈logb 2 n⌉₊
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hb : (1:ℝ)<2 := by norm_num
  have hl := logb_le_logb_of_le hb (by norm_num) hn'
  rw [logb_self_eq_one hb] at hl
  have hk : n ≤ 2^k := by
    have h := (logb_le_iff_le_rpow hb hp).mp (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h
    change (n:ℝ) ≤ (2:ℝ)^k at h
    exact_mod_cast h
  have h₁ : 1 ≤ 1 + |T 1| := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ := (le_abs_self (T 1)).trans (le_add_of_nonneg_left zero_le_one)
  refine (dyadic_bound T step h₁ h₂ k n (by omega) hk).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h₁)
  have hu : (k:ℝ) < logb 2 n + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hl)
  have hbound : (k:ℝ)*(k+5)/2 ≤ logb 2 n * (logb 2 n/2 + 7) := by
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg _) hu.le]
  refine (rpow_le_rpow_of_exponent_le hb.le hbound).trans_eq ?_
  rw [Real.rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hp]

end CLRS.Divide.Trees
