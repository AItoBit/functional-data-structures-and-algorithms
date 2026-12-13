import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Exact powers in the master theorem

CLRS §4.6.1 and Exercises 4.6-1 and 4.6-2. The index d denotes the
input b^d, so T d means the cost at b^d. The parameter b is real and
need not be an integer. The size-one boundary cost is T 0.
-/

open Filter Real Asymptotics Finset
noncomputable section
namespace CLRS.Divide.Exact

variable {a b k ε c : ℝ} {T f : ℕ → ℝ}

/-- The internal-node cost in (4.22), from the root to the last internal level. -/
def internal (a : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  ∑ j ∈ range d, a ^ j * f (d - j)

theorem internal_step (a : ℝ) (f : ℕ → ℝ) (d : ℕ) :
    internal a f (d+1) = a * internal a f d + f (d+1) := by
  rw [internal, sum_range_succ', internal, mul_sum]
  simp only [Nat.succ_sub_succ_eq_sub, pow_zero, one_mul, Nat.sub_zero, pow_succ', mul_assoc]

/-- Lemma 4.2 with the exact coefficient of the leaf term. -/
theorem expansion (hr : ∀ i, T (i+1) = a * T i + f (i+1)) (d : ℕ) :
    T d = a ^ d * T 0 + internal a f d := by
  induction d with
  | zero => simp [internal]
  | succ d ih =>
    rw [hr, ih, internal_step, pow_succ]
    ring

theorem leaf_power (ha : 1 ≤ a) (hb : 1 < b) (d : ℕ) :
    (b ^ d) ^ logb b a = a ^ d := by
  have hp := zero_lt_one.trans hb
  rw [← rpow_natCast_mul hp.le, mul_comm, rpow_mul_natCast hp.le,
      rpow_logb hp hb.ne' (zero_lt_one.trans_le ha)]

theorem lemma42 (ha : 1 ≤ a) (hb : 1 < b)
    (hr : ∀ i, T (i+1) = a * T i + f (i+1)) (d : ℕ) :
    T d = (b ^ d) ^ logb b a * T 0 + ∑ j ∈ range d, a ^ j * f (d - j) := by
  rw [leaf_power ha hb]
  exact expansion hr d

theorem cost_nonneg (ha : 1 ≤ a) (h0 : 0 ≤ T 0) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, T (i+1) = a * T i + f (i+1)) (d : ℕ) : 0 ≤ T d := by
  induction d with
  | zero => exact h0
  | succ d ih =>
    rw [hr]
    exact add_nonneg (mul_nonneg (zero_le_one.trans ha) ih) (hf _)

/-- Reverse the order of depths and charge each level per leaf. -/
theorem normalized (ha : 1 ≤ a) (hr : ∀ i, T (i+1) = a * T i + f (i+1)) (d : ℕ) :
    T d = a ^ d * (T 0 + ∑ j ∈ range d, f (j+1) / a^(j+1)) := by
  have hp := zero_lt_one.trans_le ha
  induction d with
  | zero => simp
  | succ d ih =>
    rw [hr, ih, sum_range_succ, ← add_assoc, mul_add (a^(d+1)),
        mul_div_cancel₀ _ (pow_pos hp _).ne', pow_succ', mul_assoc]

private theorem global_bound {g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 < i → 0 < g i) (h : f =O[atTop] g) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, 0 < i → f i ≤ C * g i := by
  obtain ⟨C,hC,H⟩ := isBigO_iff'.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  have aux : ∀ n : ℕ, ∃ D : ℝ, C ≤ D ∧ ∀ i : ℕ, 0 < i → i ≤ n → f i ≤ D * g i := by
    intro n
    induction n with
    | zero => exact ⟨C,le_rfl,fun _ hi hu => (not_le_of_gt hi hu).elim⟩
    | succ n ih =>
      obtain ⟨D,hD,H⟩ := ih
      refine ⟨max D (f (n+1) / g (n+1)), hD.trans (le_max_left _ _), ?_⟩
      intro i hi hu
      rcases Nat.eq_or_lt_of_le hu with rfl | lt
      · exact (div_le_iff₀ (hg _ hi)).mp (le_max_right _ _)
      · exact (H i hi (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg i hi).le)
  obtain ⟨D,hD,H'⟩ := aux N
  refine ⟨D,hC.trans_le hD, fun i hi => ?_⟩
  rcases le_total i N with hu | hl
  · exact H' _ hi hu
  · have hh := hN i hl
    rw [Real.norm_of_nonneg (hf i), Real.norm_of_nonneg (hg i hi).le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hD (hg i hi).le)

/-- Case 1 upper bound. The normalized costs form a summable geometric majorant. -/
theorem smallUpper (ha : 1 ≤ a) (hb : 1 < b) (he : 0 < ε)
    (h0 : 0 ≤ T 0) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : f =O[atTop] (fun i : ℕ => (b ^ i) ^ (logb b a - ε))) :
    T =O[atTop] (fun i : ℕ => (b ^ i) ^ logb b a) := by
  have hp := zero_lt_one.trans_le ha
  have hbp := zero_lt_one.trans hb
  obtain ⟨C,hC,H⟩ := global_bound hf (fun i _ => by positivity) h
  let q := (b ^ ε)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hb he)
  have series := (hasSum_geometric_of_lt_one hq.le hq').mul_left (C * q)
  refine IsBigO.of_bound (T 0 + C * q * (1-q)⁻¹) ?_
  filter_upwards with d
  rw [Real.norm_of_nonneg (cost_nonneg ha h0 hf hr d), leaf_power ha hb,
    Real.norm_of_nonneg (pow_pos hp _).le, normalized ha hr d, mul_comm _ (a^d)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hp _).le
  apply add_le_add le_rfl
  refine le_trans (sum_le_sum (g := fun j => C * q * q^j) ?_) ?_
  · intro j _
    apply (div_le_iff₀ (pow_pos hp _)).mpr
    apply (H (j+1) (by omega)).trans
    dsimp only
    rw [Real.rpow_sub (pow_pos hbp _), leaf_power ha hb,
      ← rpow_natCast_mul hbp.le, mul_comm ((↑(j+1) : ℝ)), rpow_mul_natCast hbp.le]
    unfold q
    rw [mul_assoc C, ← pow_succ', inv_pow, div_eq_mul_inv]
    exact le_of_eq (by ring)
  · exact (series.summable.sum_le_tsum (range d) (fun _ _ => by positivity)).trans_eq series.tsum_eq

/-- Lemma 4.3, first case. -/
theorem sumSmall (ha : 1 ≤ a) (hb : 1 < b) (he : 0 < ε)
    (hf : ∀ i, 0 ≤ f i) (h : f =O[atTop] (fun i : ℕ => (b ^ i) ^ (logb b a - ε))) :
    internal a f =O[atTop] (fun i : ℕ => (b ^ i) ^ logb b a) :=
  smallUpper ha hb he (by simp [internal]) hf (internal_step a f) h

/-- Lemma 4.4, first case. Strict positivity of the leaf cost supplies the lower bound. -/
theorem masterSmall (ha : 1 ≤ a) (hb : 1 < b) (he : 0 < ε)
    (h0 : 0 < T 0) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : f =O[atTop] (fun i : ℕ => (b ^ i) ^ (logb b a - ε))) :
    T =Θ[atTop] (fun i : ℕ => (b ^ i) ^ logb b a) := by
  have hp := zero_lt_one.trans_le ha
  refine ⟨smallUpper ha hb he h0.le hf hr h, IsBigO.of_bound (T 0)⁻¹ ?_⟩
  filter_upwards with d
  rw [Real.norm_of_nonneg (cost_nonneg ha h0.le hf hr d), leaf_power ha hb,
    Real.norm_of_nonneg (pow_pos hp _).le, le_inv_mul_iff₀ h0, mul_comm, expansion hr d]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (pow_pos hp j).le (hf _))

/-- If the normalized toll at height i is O(i^k), the sum on a path is O(d^(k+1)). -/
private theorem polynomial_total_upper (ha : 1 ≤ a) (hk : 0 ≤ k) (h0 : 0 ≤ T 0)
    (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : f =O[atTop] (fun i : ℕ => a^i * (i : ℝ)^k)) :
    T =O[atTop] (fun i : ℕ => a^i * (i : ℝ)^(k+1)) := by
  have hp := zero_lt_one.trans_le ha
  obtain ⟨C,hC,H⟩ := global_bound hf (fun i hi => by positivity) h
  refine IsBigO.of_bound (T 0 + C) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (1:ℝ) ≤ (d:ℝ)^(k+1) := Real.one_le_rpow h₁ (by positivity)
  have hs : ∑ j ∈ range d, f (j+1) / a^(j+1) ≤ C * (d:ℝ)^(k+1) := by
    calc
      _ ≤ ∑ _j ∈ range d, C * (d:ℝ)^k := by
        apply sum_le_sum
        intro j hj
        have hle : (↑(j+1) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_range.mp hj : j+1 ≤ d)
        apply (div_le_iff₀ (pow_pos hp _)).mpr
        apply (H (j+1) (by omega)).trans
        dsimp only
        rw [mul_right_comm C ((d:ℝ)^k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hle hk) (by positivity)) hC.le
      _ = C * (d:ℝ)^(k+1) := by
        rw [sum_const, card_range, nsmul_eq_mul, rpow_add_one (by positivity : (d:ℝ) ≠ 0)]
        ring
  rw [Real.norm_of_nonneg (cost_nonneg ha h0 hf hr d),
    Real.norm_of_nonneg (by positivity : 0 ≤ a^d * (d : ℝ)^(k+1)),
    normalized ha hr d, mul_left_comm (T 0 + C), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right h0 h₂) hs) (by positivity)

/-- At least half the levels have height at least d/2. For every fixed
nonnegative real k this gives the matching lower bound. -/
private theorem polynomial_total_lower (ha : 1 ≤ a) (hk : 0 ≤ k) (h0 : 0 ≤ T 0)
    (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : (fun i : ℕ => a^i * (i : ℝ)^k) =O[atTop] f) :
    (fun i : ℕ => a^i * (i : ℝ)^(k+1)) =O[atTop] T := by
  have hp := zero_lt_one.trans_le ha
  obtain ⟨C,hC,H⟩ := isBigO_iff'.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  refine IsBigO.of_bound (2 * 2^k * C) ?_
  filter_upwards [eventually_gt_atTop (2*N)] with d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let s := Ico (d/2) d
  have hstep : ∀ j ∈ s, ((d:ℝ)/2)^k ≤ C * (f (j+1) / a^(j+1)) := by
    intro j hj
    have hj' := (mem_Ico.mp hj).1
    have hle : (d:ℝ)/2 ≤ (↑(j+1):ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show d ≤ (j+1) * 2 by omega)
    have hraw := hN (j+1) (by omega)
    rw [Real.norm_of_nonneg (hf _),
      Real.norm_of_nonneg (by positivity : 0 ≤ a^(j+1) * (↑(j+1):ℝ)^k)] at hraw
    apply (Real.rpow_le_rpow (by positivity) hle hk).trans
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hp _), mul_comm]
    exact hraw
  have hbound :
      (d:ℝ)/2 * ((d:ℝ)/2)^k ≤ C * (T 0 + ∑ j ∈ range d, f (j+1) / a^(j+1)) := by
    have hcard : (d:ℝ)/2 ≤ (s.card:ℝ) := by
      rw [div_le_iff₀ (by norm_num), show s.card = d - d / 2 from Nat.card_Ico _ _]
      exact_mod_cast (show d ≤ (d - d / 2) * 2 by omega)
    calc
      _ ≤ (s.card:ℝ) * ((d:ℝ)/2)^k := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _j ∈ s, ((d:ℝ)/2)^k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, C * (f (j+1) / a^(j+1)) := sum_le_sum hstep
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ hC.le
        refine le_trans ?_ (le_add_of_nonneg_left h0)
        exact sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2)
          (fun _ _ _ => div_nonneg (hf _) (by positivity))
  rw [Real.norm_of_nonneg (cost_nonneg ha h0 hf hr d),
    Real.norm_of_nonneg (by positivity : 0 ≤ a^d * (d:ℝ)^(k+1)),
    normalized ha hr d, mul_left_comm (2 * 2^k * C)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hp d).le
  rw [mul_assoc (2 * 2^k)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbound (by positivity : (0:ℝ) ≤ 2 * 2^k))
  rw [Real.div_rpow hd'.le (by norm_num), Real.rpow_add_one hd'.ne']
  have ht : (2:ℝ)^k ≠ 0 := by positivity
  field_simp
  ring

/-- Exercise 4.6-2 in height coordinates. -/
theorem masterLog (ha : 1 ≤ a) (hk : 0 ≤ k) (h0 : 0 ≤ T 0)
    (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : f =Θ[atTop] (fun i : ℕ => a^i * (i : ℝ)^k)) :
    T =Θ[atTop] (fun i : ℕ => a^i * (i : ℝ)^(k+1)) :=
  ⟨polynomial_total_upper ha hk h0 hf hr h.1, polynomial_total_lower ha hk h0 hf hr h.2⟩

/-- Change from the height to the problem size. -/
theorem height_scale (ha : 1 ≤ a) (hb : 1 < b) (k : ℝ) :
    (fun i : ℕ => (b^i) ^ logb b a * logb 2 (b^i)^k) =Θ[atTop]
      (fun i : ℕ => a^i * (i:ℝ)^k) := by
  have hl := logb_pos (by norm_num : (1:ℝ) < 2) hb
  have he : (fun i : ℕ => (b^i) ^ logb b a * logb 2 (b^i)^k) =
      fun i : ℕ => (logb 2 b)^k * (a^i * (i:ℝ)^k) := by
    funext i
    rw [leaf_power ha hb, logb_pow, mul_rpow (Nat.cast_nonneg _) hl.le]
    ring
  rw [he, isTheta_const_mul_left (by positivity : logb 2 b ^ k ≠ 0)]
  exact isTheta_rfl

/-- Exercise 4.6-2 in the original coordinates, with arbitrary real k ≥ 0. -/
theorem masterLogBase (ha : 1 ≤ a) (hb : 1 < b) (hk : 0 ≤ k) (h0 : 0 ≤ T 0)
    (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : f =Θ[atTop] (fun i : ℕ => (b^i) ^ logb b a * logb 2 (b^i)^k)) :
    T =Θ[atTop] (fun i : ℕ => (b^i) ^ logb b a * logb 2 (b^i)^(k+1)) :=
  (masterLog ha hk h0 hf hr (h.trans (height_scale ha hb k))).trans
    (height_scale ha hb (k+1)).symm

/-- Lemma 4.4, second case, specializing the logarithmic extension to k = 0. -/
theorem masterEqual (ha : 1 ≤ a) (hb : 1 < b) (h0 : 0 ≤ T 0)
    (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : f =Θ[atTop] (fun i : ℕ => (b^i) ^ logb b a)) :
    T =Θ[atTop] (fun i : ℕ => (b^i) ^ logb b a * logb 2 (b^i)) := by
  simpa only [zero_add, Real.rpow_one] using
    masterLogBase ha hb (le_refl (0:ℝ)) h0 hf hr (by simpa only [Real.rpow_zero, mul_one] using h)

/-- Lemma 4.3, second case. -/
theorem sumEqual (ha : 1 ≤ a) (hb : 1 < b) (hf : ∀ i, 0 ≤ f i)
    (h : f =Θ[atTop] (fun i : ℕ => (b^i) ^ logb b a)) :
    internal a f =Θ[atTop] (fun i : ℕ => (b^i) ^ logb b a * logb 2 (b^i)) :=
  masterEqual ha hb (by simp [internal]) hf (internal_step a f) h

/-- The upper induction absorbs the finite initial segment into its starting
constant. The regularity estimate itself is used only beyond its threshold. -/
theorem masterRegular (ha : 1 ≤ a) (h0 : 0 ≤ T 0) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (hp : ∀ᶠ i in atTop, 0 < f i) (hc : c < 1)
    (reg : ∀ᶠ i in atTop, a * f i ≤ c * f (i+1)) :
    T =Θ[atTop] f := by
  have ha' := zero_lt_one.trans_le ha
  have ht := cost_nonneg ha h0 hf hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and reg)
  let C := max (T N / f N) (1 / (1 - c))
  have hC : 1 / (1 - c) ≤ C := le_max_right _ _
  have hC' : 0 < C := (one_div_pos.mpr (sub_pos.mpr hc)).trans_le hC
  have hscale : C*c + 1 ≤ C := by linarith [(div_le_iff₀ (sub_pos.mpr hc)).mp hC]
  constructor
  · apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop N] with d hd
    rw [Real.norm_of_nonneg (ht _), Real.norm_of_nonneg (hf _)]
    induction d, hd using Nat.le_induction with
    | base => exact (div_le_iff₀ (hN N le_rfl).1).mp (le_max_left _ _)
    | succ i hi ih =>
      rw [hr]
      calc
        _ ≤ a * (C * f i) + f (i+1) := by gcongr
        _ = C * (a * f i) + f (i+1) := by ring
        _ ≤ C * (c * f (i+1)) + f (i+1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hN i hi).2 hC'.le) le_rfl
        _ = (C * c + 1) * f (i+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hscale (hf _)
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [Real.norm_of_nonneg (ht _), Real.norm_of_nonneg (hf _), one_mul]
    obtain _|i := d
    · omega
    rw [hr]
    exact le_add_of_nonneg_left (mul_nonneg ha'.le (ht _))

/-- Lemma 4.3, third case for eventually positive tolls.
A zero tail can break the lemma as printed, as shown below. -/
theorem sumRegular (ha : 1 ≤ a) (hf : ∀ i, 0 ≤ f i)
    (hp : ∀ᶠ i in atTop, 0 < f i) (hc : c < 1)
    (reg : ∀ᶠ i in atTop, a * f i ≤ c * f (i+1)) :
    internal a f =Θ[atTop] f :=
  masterRegular ha (by simp [internal]) hf (internal_step a f) hp hc reg

/-- Lemma 4.4, third case. The printed polynomial lower bound already
implies the eventual positivity needed for the regularity argument. -/
theorem masterLarge (ha : 1 ≤ a) (hb : 1 < b) (_he : 0 < ε)
    (h0 : 0 ≤ T 0) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, T (i+1) = a * T i + f (i+1))
    (h : (fun i : ℕ => (b ^ i) ^ (logb b a + ε)) =O[atTop] f)
    (hc : c < 1) (reg : ∀ᶠ i in atTop, a * f i ≤ c * f (i+1)) :
    T =Θ[atTop] f := by
  refine masterRegular ha h0 hf hr ?_ hc reg
  obtain ⟨C,hC,H⟩ := isBigO_iff'.mp h
  filter_upwards [H] with i hi
  have hp := zero_lt_one.trans hb
  have hg : 0 < (b ^ i) ^ (logb b a + ε) := by positivity
  rw [Real.norm_of_nonneg (hf _), Real.norm_of_nonneg hg.le] at hi
  exact pos_of_mul_pos_right (hg.trans_le hi) hC.le

/-- Counterexample to Lemma 4.3(3) with mere nonnegativity. The toll is
one at height 1 and zero everywhere else. Every taller tree costs one
internally even though the root has zero cost. -/
def pulse (d : ℕ) : ℝ := if d = 1 then 1 else 0

theorem regular_zero_tail :
    (∀ i, 0 ≤ pulse i) ∧ (∀ᶠ i in atTop, 1 * pulse i ≤ (1/2) * pulse (i+1)) ∧
    ¬ internal 1 pulse =Θ[atTop] pulse := by
  have hcost : ∀ d : ℕ, internal 1 pulse (d+1) = 1 := by
    intro d
    induction d with
    | zero => rw [internal_step]; simp [internal, pulse]
    | succ d ih =>
      rw [internal_step, ih]
      simp [pulse]
  refine ⟨fun i => by unfold pulse; split <;> norm_num, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with i hi
    simp [pulse, hi.ne', show i ≠ 0 by omega]
  · intro h
    obtain ⟨C,_,H⟩ := isBigO_iff'.mp h.1
    obtain ⟨d,hd,hgt⟩ := (H.and (eventually_gt_atTop 1)).exists
    obtain _|d := d
    · omega
    rw [hcost] at hd
    norm_num [pulse,show d ≠ 0 by omega] at hd

/-- Exercise 4.6-1. Compare both ceilings against an arbitrary natural
number. The identity uses the integrality of the divisor at each step. -/
theorem iterated_ceil {b : ℕ} (hb : 0 < b) (n d : ℕ) :
    (fun m : ℕ => ⌈(m : ℝ) / b⌉₊)^[d] n = ⌈(n : ℝ) / (b : ℝ)^d⌉₊ := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    apply eq_of_forall_ge_iff
    intro m
    rw [Nat.ceil_le, div_le_iff₀ hp, ← Nat.cast_mul, Nat.cast_le, Nat.ceil_le,
      Nat.ceil_le, pow_succ, ← div_div, div_le_iff₀ hp, Nat.cast_mul]

open Classical in
/-- The cautionary example on page 98. -/
def sparseLinear (n : ℕ) : ℝ :=
  if ∃ d : ℕ, n = 2^d then n else (n:ℝ)^2

/-- Linear on powers of two, quadratic upper bound everywhere, and no
linear upper bound on the full domain. -/
theorem sparse_caution :
    (∀ d : ℕ, sparseLinear (2^d) = (2:ℝ)^d) ∧
    sparseLinear =O[atTop] (fun n : ℕ => (n:ℝ)^2) ∧
    ¬ sparseLinear =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  refine ⟨fun d => ?_, IsBigO.of_bound 1 ?_, ?_⟩
  · rw [sparseLinear,if_pos ⟨d,rfl⟩]
    norm_cast
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [one_mul, sparseLinear, Real.norm_of_nonneg (sq_nonneg _)]
    split
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      nlinarith
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
  · intro h
    obtain ⟨C,_,H⟩ := isBigO_iff'.mp h
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (H.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop C))
    let m := 2 * N + 3
    have hm : ¬∃ d : ℕ, m = 2^d := by
      rintro ⟨_|d,he⟩
      · simp only [pow_zero,m] at he
        omega
      · rw [pow_succ] at he
        unfold m at he
        omega
    obtain ⟨hh,hc⟩ := hN m (by unfold m; omega)
    have hp : (0:ℝ) < m := by unfold m; positivity
    rw [sparseLinear, if_neg hm, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg hp.le, sq] at hh
    exact (not_le_of_gt hc) (le_of_mul_le_mul_right hh hp)

/-- Exact scope of Lemma 4.3(3) with the printed hypotheses. A single
positive internal level forces a positive cost at every higher level. -/
theorem sumRegular_iff (ha : 1 ≤ a) (hf : ∀ i, 0 ≤ f i) (hc : c < 1)
    (reg : ∀ᶠ i in atTop, a * f i ≤ c * f (i+1)) :
    internal a f =Θ[atTop] f ↔ (∀ᶠ i in atTop, 0 < f i) ∨ ∀ i, f (i+1) = 0 := by
  have hp := zero_lt_one.trans_le ha
  have hi : ∀ d, 0 ≤ internal a f d :=
    cost_nonneg ha (by simp [internal]) hf (internal_step a f)
  constructor
  · intro h
    by_cases hz : ∀ i, f (i+1) = 0
    · exact .inr hz
    push_neg at hz
    obtain ⟨i,hi'⟩ := hz
    have hpos : ∀ d ≥ i+1, 0 < internal a f d := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base =>
        rw [internal_step]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (hi _)) (lt_of_le_of_ne (hf _) hi'.symm)
      | succ d _ ih =>
        rw [internal_step]
        exact add_pos_of_pos_of_nonneg (mul_pos hp ih) (hf _)
    obtain ⟨C,hC,H⟩ := isBigO_iff'.mp h.1
    left
    filter_upwards [H, eventually_ge_atTop (i+1)] with d he hd
    rw [Real.norm_of_nonneg (hi d), Real.norm_of_nonneg (hf d)] at he
    exact pos_of_mul_pos_right ((hpos d hd).trans_le he) hC.le
  · rintro (h|hz)
    · exact sumRegular ha hf h hc reg
    · apply EventuallyEq.isTheta
      filter_upwards [eventually_gt_atTop 0] with d hd
      obtain _|d := d
      · omega
      induction d with
      | zero => rw [internal_step]; simp [internal]
      | succ d ih =>
        rw [internal_step, ih (by omega), hz d, mul_zero, zero_add]

end CLRS.Divide.Exact
