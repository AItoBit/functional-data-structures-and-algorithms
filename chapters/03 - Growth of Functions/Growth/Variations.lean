import Growth.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! CLRS Exercise 3.2-8 and Problems 3-4 and 3-5. Counterexamples use actual
sequences on the natural numbers. The signs in the textbook definitions matter. -/

open Filter

noncomputable section
namespace CLRS.Growth
namespace Variations

private theorem cast_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

/- Lean's real logarithm is total. Even on the negative half-line, x log |x|
cannot grow without bound. This lets the hypothesis imply eventual positivity. -/
private theorem pos_of_large_mul_log {x : ℝ} (h : 1 < x * Real.log x) : 0 < x := by
  by_contra! hneg
  rcases hneg.eq_or_lt with he | hlt
  · norm_num [he] at h
  have hn := neg_pos.mpr hlt
  have hi := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr hn.le)) hn.le
  rw [Real.log_inv, Real.log_neg_eq_log, neg_mul_neg, mul_inv_cancel₀ hn.ne'] at hi
  exact not_le_of_gt h hi

/-- Exercise 3.2-8. Squeeze ln k between (ln n)/4 and 2 ln n. The constants
in the resulting bounds depend only on the two original Θ witnesses. -/
theorem invert_mul_log {k : ℕ → ℝ}
    (h : BigTheta (fun n => k n * Real.log (k n)) (fun n => n)) :
    BigTheta k (fun n => (n : ℝ) / Real.log n) := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  refine ⟨a / 2, 4 * b, by positivity, by positivity, ?_⟩
  have ht := cast_top.const_mul_atTop ha
  have hl := Real.tendsto_log_atTop.comp cast_top
  filter_upwards [he, ht.eventually_gt_atTop 1, ht.eventually_gt_atTop (Real.exp 1),
    cast_top.eventually_gt_atTop 1, hl.eventually_ge_atTop (-2 * Real.log a),
    hl.eventually_ge_atTop (Real.log b)] with n hn h1 h2 h3 h4 h5
  change -2 * Real.log a ≤ Real.log (n : ℝ) at h4
  change Real.log b ≤ Real.log (n : ℝ) at h5
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans h3
  have hln := Real.log_pos h3
  obtain ⟨_, hlo, hhi⟩ := hn
  have hk := pos_of_large_mul_log (h1.trans_le hlo)
  have hlk : 1 ≤ Real.log (k n) := by
    by_contra! hlt
    have hu := (Real.log_le_iff_le_exp hk).mp hlt.le
    have hu' := mul_le_mul_of_nonneg_left hlt.le hk.le
    linarith
  have hlower : Real.log (n : ℝ) ≤ 4 * Real.log (k n) := by
    have heq := Real.log_le_log (mul_pos ha hn0)
      (hlo.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hk.le) hk.le))
    rw [Real.log_mul ha.ne' hn0.ne', Real.log_mul hk.ne' hk.ne'] at heq
    linarith
  have hupper : Real.log (k n) ≤ 2 * Real.log (n : ℝ) := by
    have hkb : k n ≤ b * n := by linarith [mul_le_mul_of_nonneg_left hlk hk.le]
    have heq := Real.log_le_log hk hkb
    rw [Real.log_mul hb.ne' hn0.ne'] at heq
    linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hln]
    linarith [mul_le_mul_of_nonneg_left hupper hk.le]
  · rw [← mul_div_assoc, le_div_iff₀ hln]
    linarith [mul_le_mul_of_nonneg_left hlower hk.le]

/-! ## Problem 3-4 -/

/-- 3-4(a). One is bounded above by n on a tail, but n is unbounded. -/
theorem bigO_not_symmetric :
    (∀ᶠ n : ℕ in atTop, 0 < (1 : ℝ) ∧ 0 < (n : ℝ)) ∧
    BigO (fun _ => 1) (fun n => n) ∧ ¬ BigO (fun n => n) (fun _ => 1) := by
  refine ⟨?_, ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · filter_upwards [cast_top.eventually_gt_atTop 0] with n hn using ⟨zero_lt_one, hn⟩
  · filter_upwards [cast_top.eventually_ge_atTop 1] with n hn
    exact ⟨zero_le_one, by simpa using hn⟩
  · rintro ⟨c, _, hc⟩
    obtain ⟨n, ⟨_, h⟩, hn⟩ := (hc.and (cast_top.eventually_gt_atTop c)).exists
    dsimp only at h
    linarith

/-- 3-4(b). The minimum of one and n never exceeds one. -/
theorem sum_not_theta_min :
    ¬ BigTheta (fun n => 1 + (n : ℝ)) (fun n => min 1 (n : ℝ)) := by
  rintro ⟨_, b, _, hb, he⟩
  obtain ⟨n, ⟨_, _, h⟩, hn⟩ := (he.and (cast_top.eventually_gt_atTop b)).exists
  dsimp only at h
  linarith [mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (n : ℝ)) hb.le]

/-- 3-4(c). Taking logarithms adds a constant, absorbed by lg g ≥ 1. -/
theorem log_preserves_bigO {f g : ℕ → ℝ} (h : BigO f g)
    (hf : ∀ᶠ n in atTop, 1 ≤ f n)
    (hg : ∀ᶠ n in atTop, 1 ≤ Real.logb 2 (g n)) :
    BigO (fun n => Real.logb 2 (f n)) (fun n => Real.logb 2 (g n)) := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨|Real.logb 2 c| + 1, by positivity, ?_⟩
  filter_upwards [he, hf, hg] with n hn hfn hgn
  have hf0 := zero_lt_one.trans_le hfn
  have hg0 := pos_of_mul_pos_right (hf0.trans_le hn.2) hc.le
  refine ⟨Real.logb_nonneg (by norm_num) hfn, ?_⟩
  have hi := Real.logb_le_logb_of_le (b := 2) (by norm_num) hf0 hn.2
  rw [Real.logb_mul hc.ne' hg0.ne'] at hi
  linarith [le_abs_self (Real.logb 2 c),
    mul_le_mul_of_nonneg_left hgn (abs_nonneg (Real.logb 2 c))]

private theorem doubled_exp_gt (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * 2 ^ n < (2 : ℝ) ^ (2 * n) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    ).eventually_gt_atTop c] with n hn
  rw [two_mul, pow_add]
  exact mul_lt_mul_of_pos_right hn (by positivity)

/-- 3-4(d). Doubling the exponent preserves its linear order of growth,
but the ratio of the two exponentials is itself exponential. -/
theorem exp_not_preserve_bigO :
    BigO (fun n => 2 * (n : ℝ)) (fun n => n) ∧
    ¬ BigO (fun n => (2 : ℝ) ^ (2 * (n : ℝ))) (fun n => (2 : ℝ) ^ (n : ℝ)) := by
  refine ⟨⟨2, by norm_num, Eventually.of_forall fun n => ⟨by positivity, le_rfl⟩⟩, ?_⟩
  rintro ⟨c, _, hc⟩
  obtain ⟨n, ⟨_, h⟩, hn⟩ := (hc.and (doubled_exp_gt c)).exists
  apply not_le_of_gt hn
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) n, Nat.cast_mul, Nat.cast_ofNat]
  exact h

/-- 3-4(e). The positive sequence 1/(n+1) tends to zero. -/
theorem not_bigO_square :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1)) ∧
    ¬ BigO (fun n => 1 / ((n : ℝ) + 1)) (fun n => (1 / ((n : ℝ) + 1)) ^ 2) := by
  refine ⟨fun _ => by positivity, ?_⟩
  rintro ⟨c, _, hc⟩
  obtain ⟨n, ⟨_, h⟩, hn⟩ := (hc.and (cast_top.eventually_gt_atTop c)).exists
  have hp : 0 < (n : ℝ) + 1 := by positivity
  dsimp only at h
  rw [sq, ← mul_assoc] at h
  have he : 1 ≤ c * (1 / ((n : ℝ) + 1)) :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact h) (by positivity : 0 < 1 / ((n : ℝ) + 1))
  rw [← mul_div_assoc, le_div_iff₀ hp] at he
  linarith

/-- 3-4(f). Transpose symmetry holds. -/
theorem transpose {f g : ℕ → ℝ} (h : BigO f g) : BigOmega g f :=
  bigO_iff_bigOmega.mp h

/-- 3-4(g). Integer halving agrees with exact halving on the even subsequence
where the upper bound already fails. -/
theorem halving_changes_order :
    (∀ n : ℕ, 0 < (2 : ℝ) ^ n) ∧
    ¬ BigTheta (fun n => (2 : ℝ) ^ n) (fun n => (2 : ℝ) ^ (n / 2)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  rintro ⟨_, c, _, _, ht⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  obtain ⟨n, hn, hgt⟩ := ((eventually_ge_atTop N).and (doubled_exp_gt c)).exists
  have hu := (hN (2 * n) (by omega)).2.2
  dsimp only at hu
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hu
  exact not_le_of_gt hgt hu

/-- The same counterexample works if the argument n/2 is a real number. -/
theorem exact_halving_changes_order :
    ¬ BigTheta (fun n => (2 : ℝ) ^ n) (fun n => (2 : ℝ) ^ ((n : ℝ) / 2)) := by
  rintro ⟨_, c, _, _, ht⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  obtain ⟨n, hn, hgt⟩ := ((eventually_ge_atTop N).and (doubled_exp_gt c)).exists
  have hu := (hN (2 * n) (by omega)).2.2
  dsimp only at hu
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_natCast] at hu
  exact not_le_of_gt hgt hu

/-- 3-4(h). The summand can be any single member of the little-o class. -/
theorem add_littleO {f r : ℕ → ℝ} (h : LittleO r f) :
    BigTheta (fun n => f n + r n) f := by
  refine ⟨1, 2, zero_lt_one, by norm_num, ?_⟩
  filter_upwards [h 1 zero_lt_one] with n hn
  exact ⟨hn.1.trans hn.2.le, by linarith [hn.1], by linarith [hn.2]⟩

/-! ## Problem 3-5 -/

/-- The constant must be uniform over the infinite set of sizes. -/
def OmegaInf (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ {n | 0 ≤ c * g n ∧ c * g n ≤ f n}.Infinite

/-- 3-5(a). If the upper bound with constant one fails arbitrarily far out,
the very same constant works for the infinitely-often lower bound. -/
theorem bigO_or_omegaInf {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    BigO f g ∨ OmegaInf f g := by
  by_cases hu : ∀ᶠ n in atTop, f n ≤ 1 * g n
  · exact Or.inl ⟨1, zero_lt_one, hf.and hu⟩
  right
  refine ⟨1, zero_lt_one, Nat.frequently_atTop_iff_infinite.mp ?_⟩
  exact ((not_eventually.mp hu).and_eventually hg).mono fun n hn =>
    ⟨by simpa using hn.2, (lt_of_not_ge hn.1).le⟩

/-- 3-5(b). Every eventual lower bound also holds infinitely often. -/
theorem omegaInf_of_bigOmega {f g : ℕ → ℝ} (h : BigOmega f g) : OmegaInf f g := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, hc, Nat.frequently_atTop_iff_infinite.mp he.frequently⟩

/-- A positive cost with expensive even sizes and cheap odd sizes. -/
def alternatingCost (n : ℕ) : ℝ := if n % 2 = 0 then ((n : ℝ) + 1) ^ 2 else 1

/-- 3-5(a,b). The new lower bound detects unboundedly many expensive sizes
but cannot justify a lower bound for every sufficiently large input size.
The ordinary O-or-Ω dichotomy fails even for strictly positive costs. -/
theorem alternating_cost_separation :
    (∀ n, 0 < alternatingCost n) ∧
    ¬ BigO alternatingCost (fun n => (n : ℝ) + 1) ∧
    ¬ BigOmega alternatingCost (fun n => (n : ℝ) + 1) ∧
    OmegaInf alternatingCost (fun n => (n : ℝ) + 1) := by
  have hp : ∀ n, 0 < alternatingCost n := by
    intro n
    unfold alternatingCost
    split <;> positivity
  have hu : ¬ BigO alternatingCost (fun n => (n : ℝ) + 1) := by
    rintro ⟨c, _, hc⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and (cast_top.eventually_gt_atTop c))
    obtain ⟨⟨_, hu⟩, hgt⟩ := hN (2 * N) (by omega)
    simp only [alternatingCost, if_pos (show 2 * N % 2 = 0 by omega), sq] at hu
    exact not_le_of_gt (show c < ((2 * N : ℕ) : ℝ) + 1 by linarith)
      (le_of_mul_le_mul_right hu (by positivity))
  refine ⟨hp, hu, ?_, (bigO_or_omegaInf (Eventually.of_forall fun n => (hp n).le)
    (g := fun n => (n : ℝ) + 1) (Eventually.of_forall fun _ => by positivity)).resolve_left hu⟩
  rintro ⟨c, hc, he⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and ((cast_top.const_mul_atTop hc).eventually_gt_atTop 1))
  obtain ⟨⟨_, hlo⟩, hgt⟩ := hN (2 * N + 1) (by omega)
  simp only [alternatingCost, if_neg (show (2 * N + 1) % 2 ≠ 0 by omega)] at hlo
  linarith

/-- The two alternatives in 3-5(a) can also both hold. -/
theorem both_bounds {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) :
    BigO f f ∧ OmegaInf f f :=
  ⟨BigO.refl hf, omegaInf_of_bigOmega (BigOmega.refl hf)⟩

def AbsO (f g : ℕ → ℝ) : Prop := BigO (fun n => |f n|) g

/-- 3-5(c). Both directions survive. The ordinary Ω hypothesis already
ensures the eventual sign needed to remove the absolute value. -/
theorem theta_iff_absO_omega {f g : ℕ → ℝ} : BigTheta f g ↔ AbsO f g ∧ BigOmega f g := by
  rw [bigTheta_iff]
  constructor
  · rintro ⟨⟨c, hc, he⟩, hlo⟩
    refine ⟨⟨c, hc, ?_⟩, hlo⟩
    filter_upwards [he] with n hn
    rw [abs_of_nonneg hn.1]
    exact hn
  · rintro ⟨⟨c, hc, he⟩, hlo⟩
    refine ⟨⟨c, hc, ?_⟩, hlo⟩
    obtain ⟨_, _, ht⟩ := hlo
    filter_upwards [he, ht] with n hn hm
    exact ⟨hm.1.trans hm.2, (le_abs_self _).trans hn.2⟩

/-- Real exponents are allowed. The binary logarithm is at least one on a tail. -/
def polylogFactor (k : ℝ) (n : ℕ) : ℝ := (Real.logb 2 n) ^ k

def SoftO (f g : ℕ → ℝ) : Prop :=
  ∃ c k : ℝ, 0 < c ∧ 0 < k ∧
    ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ c * g n * polylogFactor k n

def SoftOmega (f g : ℕ → ℝ) : Prop :=
  ∃ c k : ℝ, 0 < c ∧ 0 < k ∧
    ∀ᶠ n in atTop, 0 ≤ c * g n / polylogFactor k n ∧ c * g n / polylogFactor k n ≤ f n

/-- A single exponent must work on both sides. -/
def SoftTheta (f g : ℕ → ℝ) : Prop :=
  ∃ a b k : ℝ, 0 < a ∧ 0 < b ∧ 0 < k ∧
    ∀ᶠ n in atTop, 0 ≤ a * g n / polylogFactor k n ∧
      a * g n / polylogFactor k n ≤ f n ∧ f n ≤ b * g n * polylogFactor k n

/-- 3-5(d). Combine unrelated logarithmic losses by taking their maximum. -/
theorem softTheta_iff {f g : ℕ → ℝ} : SoftTheta f g ↔ SoftO f g ∧ SoftOmega f g := by
  constructor
  · rintro ⟨a, b, k, ha, hb, hk, he⟩
    exact ⟨⟨b, k, hb, hk, he.mono fun _ h => ⟨h.1.trans h.2.1, h.2.2⟩⟩,
      ⟨a, k, ha, hk, he.mono fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  · rintro ⟨⟨b, j, hb, hj, hu⟩, ⟨a, k, ha, _, hl⟩⟩
    refine ⟨a, b, max j k, ha, hb, hj.trans_le (le_max_left _ _), ?_⟩
    have ht := (Real.tendsto_logb_atTop (show (1 : ℝ) < 2 by norm_num)).comp cast_top
    filter_upwards [hu, hl, ht.eventually_ge_atTop 1] with n hn hm hlg
    have hl0 : 0 < Real.logb 2 (n : ℝ) := zero_lt_one.trans_le hlg
    have hp : ∀ t, 0 < polylogFactor t n := Real.rpow_pos_of_pos hl0
    have hag : 0 ≤ a * g n := by
      have hh := (le_div_iff₀ (hp k)).mp hm.1
      simpa using hh
    have hg := nonneg_of_mul_nonneg_right hag ha
    exact ⟨div_nonneg hag (hp _).le,
      (div_le_div_of_nonneg_left hag (hp k)
        (Real.rpow_le_rpow_of_exponent_le hlg (le_max_right j k))).trans hm.2,
      hn.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlg (le_max_left j k)) (mul_nonneg hb.le hg))⟩

end Variations
end CLRS.Growth
