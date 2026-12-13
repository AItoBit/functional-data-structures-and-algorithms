import Divide.Strassen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Theta

/-!
# §4.2. Matrix running times, padding and alternative block decompositions

Every exponent comparison below is certified by an integer power comparison.
In particular, distinguishing Pan's 68 and 70 schemes needs more precision
than comparing their exponents rounded to four decimal places supplies.
-/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Strassen

/-- Two integer power comparisons exhibit a rational number strictly
between two logarithms. -/
private theorem separate {b k c l p q : ℕ} (hb : 1 < b) (hc : 1 < c)
    (hk : 0 < k) (hq : 0 < q)
    (h₁ : k ^ q < b ^ p) (h₂ : c ^ p < l ^ q) :
    logb b k < logb c l := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hc' : (1:ℝ) < c := by exact_mod_cast hc
  have left := Real.logb_lt_logb hb' (by positivity)
    (show (k : ℝ) ^ q < (b : ℝ) ^ p by exact_mod_cast h₁)
  have right := Real.logb_lt_logb hc' (by positivity)
    (show (c : ℝ) ^ p < (l : ℝ) ^ q by exact_mod_cast h₂)
  rw [logb_pow, logb_pow, logb_self_eq_one hb', mul_one] at left
  rw [logb_pow, logb_pow, logb_self_eq_one hc', mul_one] at right
  exact lt_of_mul_lt_mul_left (left.trans right) hp.le

theorem strassen_exponent_bounds :
    2.80 < logb 2 7 ∧ logb 2 7 < 2.81 := by
  have lo := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity)
    (by norm_num : (2:ℝ)^14 < 7^5)
  have hi := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity)
    (by norm_num : (7:ℝ)^100 < 2^281)
  simp only [logb_pow, logb_self_eq_one (by norm_num : (1:ℝ)<2)] at lo hi
  norm_num at lo hi
  constructor <;> linarith

/-- Exercise 4.2-4. The threshold is inclusive at 21. -/
theorem ternary_exponent (k : ℕ) (hk : 1 ≤ k) :
    logb 3 k < logb 2 7 ↔ k ≤ 21 := by
  have good : logb 3 21 < logb 2 7 := by
    exact_mod_cast separate (b:=3) (k:=21) (c:=2) (l:=7) (p:=14) (q:=5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad : logb 2 7 < logb 3 22 := by
    exact_mod_cast separate (b:=2) (k:=7) (c:=3) (l:=22) (p:=45) (q:=16)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  constructor
  · intro h
    by_contra! h'
    exact not_le_of_gt (h.trans bad) (logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (show 22 ≤ k by omega)))
  · intro h
    exact (logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)).trans_lt good

set_option exponentiation.threshold 4096 in
/-- Exercise 4.2-5. The rational separators are 2524/903, 805/288 and 14/5. -/
theorem pan_exponents :
    logb 70 143640 < logb 68 132464 ∧
    logb 68 132464 < logb 72 155424 ∧
    logb 72 155424 < logb 2 7 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast separate (b:=70) (k:=143640) (c:=68) (l:=132464) (p:=2524) (q:=903)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact_mod_cast separate (b:=68) (k:=132464) (c:=72) (l:=155424) (p:=805) (q:=288)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact_mod_cast separate (b:=72) (k:=155424) (c:=2) (l:=7) (p:=14) (q:=5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exercise 4.5-2. At 49 products the exponent ties Strassen's. -/
theorem caesar_exponent (k : ℕ) (hk : 1 ≤ k) :
    logb 4 k < logb 2 7 ↔ k ≤ 48 := by
  have h : (4 : ℝ) ^ logb 2 7 = 49 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, ← rpow_pow_comm (by norm_num),
      rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [logb_lt_iff_lt_rpow (by norm_num) (by positivity), h]
  exact_mod_cast (show k < 49 ↔ k ≤ 48 by omega)

theorem power_gap {r s : ℝ} (h : r < s) :
    (fun n : ℕ => (n : ℝ)^r) =o[atTop] (fun n : ℕ => (n : ℝ)^s) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun e => absurd e (Real.rpow_pos_of_pos (by positivity) s).ne'
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, neg_sub]
  exact rpow_sub (by positivity) _ _

/-- If d is the first depth with n ≤ b^d then k^d differs from
n^(log_b k) by at most the factor k. -/
theorem padded_power_bounds {b k n : ℕ} (hb : 1 < b) (hk : 1 ≤ k) (hn : 0 < n) :
    (n : ℝ)^logb b k ≤ (k : ℝ)^Nat.clog b n ∧
    (k : ℝ)^Nat.clog b n ≤ k * (n : ℝ)^logb b k := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp := Real.logb_nonneg hb' hk'
  have he (d : ℕ) : ((b:ℝ)^d)^logb b k = (k:ℝ)^d := by
    rw [← rpow_pow_comm (by positivity), rpow_logb (by positivity) hb'.ne' (by positivity)]
  constructor
  · rw [← he]
    exact rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_pow_clog hb n) hp
  · rcases Nat.eq_or_lt_of_le hn with h | h
    · subst n
      simpa using hk'
    · have hpos := Nat.clog_pos hb h
      have hl := Nat.pow_pred_clog_lt_self hb h
      have hs := (Nat.succ_pred_eq_of_pos hpos).symm
      rw [hs, pow_succ', ← he]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (by exact_mod_cast hl.le) hp) (by positivity)

/-- Pointwise bounds for the exact schedule in §4.2, including padding. -/
theorem recursive_work_bounds (m : Method) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^logb 2 (calls m) ≤ work m (Nat.clog 2 n) ∧
    (work m (Nat.clog 2 n):ℝ) ≤ (calls m : ℝ)^2 * (n:ℝ)^logb 2 (calls m) := by
  have hm : 1 ≤ calls m := by cases m <;> decide
  obtain ⟨hl,hu⟩ := padded_power_bounds (b:=2) (by decide) hm hn
  obtain ⟨hl',hu'⟩ := work_bounds m (Nat.clog 2 n)
  push_cast at hl hu
  constructor
  · exact hl.trans (by exact_mod_cast hl')
  · rw [sq, mul_assoc]
    exact le_trans (by exact_mod_cast hu') (mul_le_mul_of_nonneg_left hu (by positivity))

private theorem theta_of_pointwise {f g : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hg : ∀ n : ℕ, 0 < n → 0 ≤ g n)
    (h : ∀ n : ℕ, 0 < n → a * g n ≤ f n ∧ f n ≤ b * g n) : f =Θ[atTop] g := by
  have hf (n : ℕ) (hn : 0 < n) := (mul_nonneg ha.le (hg n hn)).trans (h n hn).1
  constructor
  · apply IsBigO.of_bound b
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (hf n hn), Real.norm_of_nonneg (hg n hn)]
    exact (h n hn).2
  · apply IsBigO.of_bound a⁻¹
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (hf n hn), Real.norm_of_nonneg (hg n hn), le_inv_mul_iff₀ ha]
    exact (h n hn).1

def time (m : Method) (n : ℕ) : ℝ := work m (Nat.clog 2 n)

theorem recursive_theta (m : Method) :
    time m =Θ[atTop] (fun n : ℕ => (n:ℝ)^logb 2 (calls m)) := by
  refine theta_of_pointwise (b := (calls m:ℝ)^2) one_pos (fun _ _ => by positivity) ?_
  intro n hn
  rw [one_mul]
  exact recursive_work_bounds m hn

theorem strassen_theta :
    time .seven =Θ[atTop] (fun n : ℕ => (n:ℝ)^logb 2 7) := by
  simpa only [calls, Nat.cast_ofNat] using recursive_theta .seven

theorem eight_theta :
    time .eight =Θ[atTop] (fun n : ℕ => (n:ℝ)^3) := by
  have h : logb 2 8 = (↑(3:ℕ) : ℝ) := by
    rw [show (8:ℝ) = 2 ^ (3:ℕ) by norm_num, logb_pow, logb_self_eq_one (by norm_num), mul_one]
  have t := recursive_theta .eight
  simp only [calls, Nat.cast_ofNat] at t
  simpa only [h, Real.rpow_natCast] using t

theorem strassen_subcubic :
    time .seven =o[atTop] time .eight := by
  have h := power_gap (show logb 2 7 < (↑(3:ℕ):ℝ) by
    push_cast; linarith [strassen_exponent_bounds.2])
  simp only [Real.rpow_natCast] at h
  exact (strassen_theta.trans_isLittleO h).trans_isTheta eight_theta.symm

/-- Exercise 4.2-6. Uniform constants even when k depends on n. -/
theorem rectangular_theta (k : ℕ → ℕ) :
    ((fun n : ℕ => (tallWideWork (k n) n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (k n : ℝ)^2 * (n:ℝ)^logb 2 7)) ∧
    ((fun n : ℕ => (wideTallWork (k n) n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (k n : ℝ) * (n:ℝ)^logb 2 7)) := by
  have H (n : ℕ) (hn : 0 < n) :
      (n:ℝ)^logb 2 7 ≤ work .seven (Nat.clog 2 n) ∧
      (work .seven (Nat.clog 2 n):ℝ) ≤ (7:ℝ)^2 * (n:ℝ)^logb 2 7 := by
    simpa only [calls, Nat.cast_ofNat] using recursive_work_bounds .seven hn
  constructor
  · refine theta_of_pointwise (b := (7:ℝ)^2) one_pos (fun _ _ => by positivity) ?_
    intro n hn
    simp only [tallWideWork, Nat.cast_mul, Nat.cast_pow, one_mul]
    rw [mul_left_comm ((7:ℝ)^2)]
    exact ⟨mul_le_mul_of_nonneg_left (H n hn).1 (by positivity),
      mul_le_mul_of_nonneg_left (H n hn).2 (by positivity)⟩
  · refine theta_of_pointwise (b := 50) one_pos (fun _ _ => by positivity) ?_
    intro n hn
    have hs : (n:ℝ)^2 ≤ (n:ℝ)^logb 2 7 := by
      rw [← Real.rpow_two]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (by linarith [strassen_exponent_bounds.1])
    simp only [wideTallWork, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, one_mul, ← mul_add]
    rw [mul_left_comm (50:ℝ)]
    constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    · exact (H n hn).1.trans (le_add_of_nonneg_right (by positivity))
    · linarith [(H n hn).2]

/-! ## The alternative multiplication schemes

A depth d input has side b^d. The toll at the next level is bounded by
a constant times the area of a child, which is equivalent to an upper
bound in terms of the parent area for fixed b. No lower bound on that toll
is needed when there are more than b² recursive products.
-/

structure Scheme (b k : ℕ) (T : ℕ → ℝ) : Prop where
  leaf : 0 < T 0
  levels : ∃ c : ℝ, 0 ≤ c ∧ ∀ d : ℕ,
    k * T d ≤ T (d+1) ∧ T (d+1) ≤ k * T d + c * ((b:ℝ)^d)^2

variable {b k : ℕ} {T : ℕ → ℝ}

theorem Scheme.lower (h : Scheme b k T) (d : ℕ) :
    T 0 * (k:ℝ)^d ≤ T d := by
  obtain ⟨_,_,hc⟩ := h.levels
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hc d).1

theorem Scheme.upper (h : Scheme b k T) {p : ℕ} (hkp : k ≤ p) (hbp : b^2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, T d ≤ C * (p:ℝ)^d := by
  obtain ⟨c,hc,he⟩ := h.levels
  have ht := h.leaf
  have hk : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hb : (b:ℝ)^2 + 1 ≤ p := by exact_mod_cast hbp
  refine ⟨T 0 + c, by positivity, fun d => ?_⟩
  suffices T d + c * ((b:ℝ)^d)^2 ≤ (T 0 + c) * (p:ℝ)^d from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction d with
  | zero => simp
  | succ d ih =>
    have ht' : 0 ≤ T d := le_trans (by positivity) (h.lower d)
    calc
      _ ≤ k * T d + c * ((b:ℝ)^d)^2 + c * ((b:ℝ)^(d+1))^2 :=
        add_le_add_right (he d).2 _
      _ = k * T d + ((b:ℝ)^2 + 1) * (c * ((b:ℝ)^d)^2) := by rw [pow_succ]; ring
      _ ≤ p * T d + p * (c * ((b:ℝ)^d)^2) :=
        add_le_add (mul_le_mul_of_nonneg_right hk ht') (mul_le_mul_of_nonneg_right hb (by positivity))
      _ = (p:ℝ) * (T d + c * ((b:ℝ)^d)^2) := (mul_add _ _ _).symm
      _ ≤ (p:ℝ) * ((T 0 + c) * (p:ℝ)^d) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (T 0 + c) * (p:ℝ)^(d+1) := by rw [pow_succ]; ring

theorem Scheme.theta (h : Scheme b k T) (hb : 1 < b) (hk : b^2 < k) :
    (fun n => T (Nat.clog b n)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^logb b k) := by
  obtain ⟨C,hC,H⟩ := h.upper le_rfl hk
  refine theta_of_pointwise (b := C*k) h.leaf (fun _ _ => by positivity) ?_
  intro n hn
  obtain ⟨lo,hi⟩ := padded_power_bounds hb (k := k) (by omega) hn
  rw [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left lo h.leaf.le).trans (h.lower _),
    (H _).trans (mul_le_mul_of_nonneg_left hi hC.le)⟩

/-- A sufficient and necessary comparison with Strassen's method, including
the range k ≤ b² for a positive threshold p > b². -/
private theorem faster_iff_cutoff (h : Scheme b k T) (hb : 1 < b) (hk : 1 ≤ k)
    {p : ℕ} (hp : b^2 < p)
    (cut : ∀ t : ℕ, 1 ≤ t → (logb b t < logb 2 7 ↔ t ≤ p)) :
    ((fun n => T (Nat.clog b n)) =o[atTop] time .seven) ↔ k ≤ p := by
  constructor
  · intro faster
    by_contra! hbig
    have hexp : logb 2 7 ≤ logb b k :=
      le_of_not_gt fun hlt => not_le_of_gt hbig ((cut k hk).mp hlt)
    have hcomp : (fun n : ℕ => (n:ℝ)^logb 2 7) =O[atTop] (fun n : ℕ => (n:ℝ)^logb b k) := by
      apply IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp
    apply faster.not_isBigO _ ((strassen_theta.trans_isBigO hcomp).trans_isTheta
      (h.theta hb (hp.trans hbig)).symm)
    apply Eventually.frequently
    filter_upwards with n
    exact ((mul_pos h.leaf (pow_pos (by positivity) _)).trans_le (h.lower _)).ne'
  · intro hsmall
    obtain ⟨C,hC,H⟩ := h.upper hsmall hp
    have hcomp : (fun n => T (Nat.clog b n)) =O[atTop] (fun n : ℕ => (n:ℝ)^logb b p) := by
      apply IsBigO.of_bound (C * p)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have ht : 0 ≤ T (Nat.clog b n) := (mul_nonneg h.leaf.le (by positivity)).trans (h.lower _)
      rw [Real.norm_of_nonneg ht, Real.norm_of_nonneg (by positivity), mul_assoc]
      exact (H _).trans (mul_le_mul_of_nonneg_left
        (padded_power_bounds (k:=p) hb (by omega) hn).2 hC.le)
    exact (hcomp.trans_isLittleO (power_gap ((cut p (by omega)).mpr le_rfl))).trans_isTheta
      strassen_theta.symm

/-- Exercise 4.2-4. The threshold is both necessary and sufficient.
The claim is conditional on a multiplication scheme using k products. -/
theorem ternary_faster_iff (h : Scheme 3 k T) (hk : 1 ≤ k) :
    ((fun n => T (Nat.clog 3 n)) =o[atTop] time .seven) ↔ k ≤ 21 := by
  apply faster_iff_cutoff h (by decide) hk (by decide)
  simpa using ternary_exponent

theorem ternary_optimal_time (h : Scheme 3 21 T) :
    (fun n => T (Nat.clog 3 n)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^logb 3 21) := by
  simpa using h.theta (by decide) (by decide)

/-- Exercise 4.5-2. The maximal product count is 48. -/
theorem caesar_faster_iff (h : Scheme 4 k T) (hk : 1 ≤ k) :
    ((fun n => T (Nat.clog 4 n)) =o[atTop] time .seven) ↔ k ≤ 48 := by
  apply faster_iff_cutoff h (by decide) hk (by decide)
  simpa using caesar_exponent

/-- Exercise 4.2-5. The 70 by 70 scheme is asymptotically fastest.
All three schemes beat the seven-product binary scheme. -/
theorem pan_times {A B C : ℕ → ℝ}
    (hA : Scheme 68 132464 A) (hB : Scheme 70 143640 B) (hC : Scheme 72 155424 C) :
    ((fun n => B (Nat.clog 70 n)) =o[atTop] (fun n => A (Nat.clog 68 n))) ∧
    ((fun n => A (Nat.clog 68 n)) =o[atTop] (fun n => C (Nat.clog 72 n))) ∧
    ((fun n => C (Nat.clog 72 n)) =o[atTop] time .seven) := by
  have a := hA.theta (by decide) (by decide)
  have b := hB.theta (by decide) (by decide)
  have c := hC.theta (by decide) (by decide)
  push_cast at a b c
  obtain ⟨h₁,h₂,h₃⟩ := pan_exponents
  exact ⟨(b.trans_isLittleO (power_gap h₁)).trans_isTheta a.symm,
    (a.trans_isLittleO (power_gap h₂)).trans_isTheta c.symm,
    (c.trans_isLittleO (power_gap h₃)).trans_isTheta strassen_theta.symm⟩

end CLRS.Divide.Strassen
