import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! §3.2 and Problem 3-1. Compare functions of integer input sizes using real
powers. Keeping the lower terms in a finite sum also handles degree zero. -/

noncomputable section
open Real Asymptotics Filter Topology
namespace CLRS.Growth

theorem smallerPower {a b : ℝ} (h : a < b) :
    (fun n : ℕ => (n : ℝ) ^ a) =o[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun e => absurd e (Real.rpow_pos_of_pos (by positivity) b).ne'
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, neg_sub]
  exact Real.rpow_sub (by positivity) _ _

/-- (3.10), for arbitrary real powers, including negative exponents. -/
theorem powerLittleExp (b : ℝ) {a : ℝ} (ha : 1 < a) :
    (fun n : ℕ => (n : ℝ) ^ b) =o[atTop] (fun n : ℕ => a ^ n) := by
  refine ((isLittleO_rpow_exp_pos_mul_atTop b (log_pos ha)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).trans_eventuallyEq ?_
  filter_upwards with n
  simp only [Function.comp_apply, mul_comm (log a), exp_nat_mul,
    exp_log (zero_lt_one.trans ha)]

theorem powerExpLimit (b : ℝ) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ b / a ^ n) atTop (𝓝 0) :=
  (powerLittleExp b ha).tendsto_div_nhds_zero

/-- Binary polylogarithms are smaller than every positive power. -/
theorem polylogLittlePower (b : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun n : ℕ => (logb 2 n) ^ b) =o[atTop] (fun n : ℕ => (n : ℝ) ^ a) := by
  have h := (isLittleO_log_rpow_rpow_atTop b ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h.const_mul_left ((log 2 ^ b)⁻¹)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hx : (1 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply]
  rw [logb, div_rpow (log_pos hx).le (log_pos (by norm_num : (1:ℝ) < 2)).le,
    div_eq_mul_inv, mul_comm]

def PolynomiallyBounded (f : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ f n) ∧ ∃ k : ℝ, f =O[atTop] (fun n : ℕ => (n : ℝ) ^ k)

def PolylogarithmicallyBounded (f : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ f n) ∧ ∃ k : ℝ, f =O[atTop] (fun n : ℕ => logb 2 n ^ k)

theorem polylogBound_imp_polyBound {f : ℕ → ℝ} (h : PolylogarithmicallyBounded f) :
    PolynomiallyBounded f := by
  obtain ⟨hp,k,hk⟩ := h
  exact ⟨hp,1,hk.trans (polylogLittlePower k one_pos).isBigO⟩

def polyValue (a : ℕ → ℝ) (d n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (d+1), a i * (n : ℝ) ^ i

theorem lowerTerms (a : ℕ → ℝ) (d : ℕ) :
    (fun n : ℕ => ∑ i ∈ Finset.range d, a i * (n : ℝ) ^ i) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ d) := by
  apply IsLittleO.sum (A := fun (i n : ℕ) => a i * (n : ℝ) ^ i)
  intro i hi
  have h : (i : ℝ) < (d : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
  simpa only [Real.rpow_natCast] using (smallerPower h).const_mul_left (a i)

theorem polyEventuallyPos {a : ℕ → ℝ} {d : ℕ} (ha : 0 < a d) :
    ∀ᶠ n in atTop, 0 < polyValue a d n := by
  filter_upwards [(lowerTerms a d).bound (half_pos ha), eventually_gt_atTop 0] with n hn hpos
  have hp : 0 < (n : ℝ) ^ d := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp.le] at hn
  rw [polyValue, Finset.sum_range_succ]
  linarith [(abs_le.mp hn).1, mul_pos ha hp]

theorem polySign {a : ℕ → ℝ} {d : ℕ} (ha : a d ≠ 0) :
    (∀ᶠ n in atTop, 0 < polyValue a d n) ↔ 0 < a d := by
  refine ⟨fun h => ?_, polyEventuallyPos⟩
  by_contra! hneg
  obtain ⟨n,h₁,h₂⟩ := (h.and (polyEventuallyPos (a := fun i => -a i) (d := d)
    (neg_pos.mpr (lt_of_le_of_ne hneg ha)))).exists
  simp only [polyValue, neg_mul, Finset.sum_neg_distrib] at h₁ h₂
  linarith

theorem polyTheta {a : ℕ → ℝ} {d : ℕ} (ha : 0 < a d) :
    polyValue a d =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (d : ℝ)) := by
  have h := (lowerTerms a d).add_isTheta
    ((isTheta_refl (fun n : ℕ => (n : ℝ) ^ d) atTop).const_mul_left ha.ne')
  simpa only [polyValue, Finset.sum_range_succ, Pi.add_def, Real.rpow_natCast,
    show polyValue a d = (fun n : ℕ => ∑ i ∈ Finset.range (d+1), a i * (n : ℝ) ^ i) from rfl] using h

/-- Problem 3-1(a–e), with a single coefficient sequence and real k in all five clauses. -/
theorem polynomialGrowth {a : ℕ → ℝ} {d : ℕ} (ha : 0 < a d) (k : ℝ) :
    ((d : ℝ) ≤ k → polyValue a d =O[atTop] (fun n : ℕ => (n : ℝ) ^ k)) ∧
    (k ≤ (d : ℝ) → (fun n : ℕ => (n : ℝ) ^ k) =O[atTop] polyValue a d) ∧
    (k = (d : ℝ) → polyValue a d =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ k)) ∧
    ((d : ℝ) < k → polyValue a d =o[atTop] (fun n : ℕ => (n : ℝ) ^ k)) ∧
    (k < (d : ℝ) → (fun n : ℕ => (n : ℝ) ^ k) =o[atTop] polyValue a d) := by
  have h := polyTheta ha
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => hk.symm ▸ h,
    fun hk => h.trans_isLittleO (smallerPower hk),
    fun hk => (smallerPower hk).trans_isTheta h.symm⟩
  · rcases hk.eq_or_lt with rfl | hl
    · exact h.isBigO
    · exact h.isBigO.trans (smallerPower hl).isBigO
  · rcases hk.eq_or_lt with rfl | hl
    · exact h.isBigO_symm
    · exact (smallerPower hl).isBigO.trans h.isBigO_symm

end CLRS.Growth
