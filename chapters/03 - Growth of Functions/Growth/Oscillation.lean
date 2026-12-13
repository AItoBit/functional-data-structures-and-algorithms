import Growth.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Oscillatory exponents

CLRS §3.1 and Problem 3-2(c). Input sizes are integers. Rounding each of the
peaks and troughs to a nearby integer gives arbitrarily large arguments at
which the sine is close enough to an extremum for the exponent gap to persist.
-/

open Filter Real

namespace CLRS.Growth

private theorem frequent_phase (a : ℝ) :
    ∃ᶠ n : ℕ in atTop, ∃ d : ℝ, 7 / 8 ≤ cos d ∧ sin n = sin (d + a) := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k, hk⟩ := exists_nat_gt (((N : ℝ) + 1 - a) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hk
  let x := a + (k : ℝ) * (2 * π)
  have hx : (N : ℝ) + 1 < x := by unfold x; linarith
  let n := ⌊x + 1 / 2⌋₊
  have hn : (n : ℝ) ≤ x + 1 / 2 :=
    Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hn' : x + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnN : (N : ℝ) ≤ n := by linarith
  refine ⟨n, by exact_mod_cast hnN, (n : ℝ) - x, ?_, ?_⟩
  · have hd : ((n : ℝ) - x) ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - x + 1 / 2)
        (by linarith : 0 ≤ 1 / 2 - ((n : ℝ) - x))]
    exact le_trans (by linarith) one_sub_sq_div_two_le_cos
  · rw [← sin_add_nat_mul_two_pi ((n : ℝ) - x + a) k]
    congr 1
    unfold x
    ring

theorem sin_often_high : ∃ᶠ n : ℕ in atTop, 7 / 8 ≤ sin n := by
  refine (frequent_phase (π / 2)).mono ?_
  rintro n ⟨d, hd, he⟩
  rwa [he, sin_add_pi_div_two]

theorem sin_often_low : ∃ᶠ n : ℕ in atTop, sin n ≤ -(7 / 8) := by
  refine (frequent_phase (-(π / 2))).mono ?_
  rintro n ⟨d, hd, he⟩
  rwa [he, ← sub_eq_add_neg, sin_sub_pi_div_two, neg_le_neg_iff]

/-- An exponent advantage by any fixed positive amount on arbitrarily large
inputs suffices to contradict every proposed uniform upper bound. -/
theorem not_bigO_rpow_of_gap {f g : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∃ᶠ n in atTop, a + g n ≤ f n) :
    ¬ BigO (fun n => (n : ℝ) ^ f n) (fun n => (n : ℝ) ^ g n) := by
  rintro ⟨c, _, hc⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hgap, ⟨_, hb⟩, hpow, hn⟩ :=
    (h.and_eventually (hc.and ((ht.eventually (eventually_gt_atTop c)).and
      (eventually_ge_atTop 1)))).exists
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hd := Real.rpow_le_rpow_of_exponent_le hn' hgap
  rw [Real.rpow_add hp] at hd
  exact (not_lt_of_ge (hd.trans hb))
    (mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hp _))

/-- Problem 3-2(c), in both directions. -/
theorem sqrt_sin_incomparable :
    ¬ BigO (fun n : ℕ => Real.sqrt n) (fun n : ℕ => (n : ℝ) ^ Real.sin n) ∧
    ¬ BigO (fun n : ℕ => (n : ℝ) ^ Real.sin n) (fun n : ℕ => Real.sqrt n) := by
  simp only [Real.sqrt_eq_rpow]
  constructor
  · exact not_bigO_rpow_of_gap (a := 1 / 4) (by norm_num)
      (sin_often_low.mono fun _ h => by linarith)
  · exact not_bigO_rpow_of_gap (a := 1 / 4) (by norm_num)
      (sin_often_high.mono fun _ h => by linarith)

/-- The counterexample to trichotomy on p. 52. -/
theorem linear_sin_incomparable :
    ¬ BigO (fun n : ℕ => (n : ℝ)) (fun n : ℕ => (n : ℝ) ^ (1 + Real.sin n)) ∧
    ¬ BigO (fun n : ℕ => (n : ℝ) ^ (1 + Real.sin n)) (fun n : ℕ => (n : ℝ)) := by
  have h : (fun n : ℕ => (n : ℝ)) = (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) :=
    funext fun _ => (Real.rpow_one _).symm
  rw [h]
  constructor
  · exact not_bigO_rpow_of_gap (a := 1 / 2) (by norm_num)
      (sin_often_low.mono fun _ h => by linarith)
  · exact not_bigO_rpow_of_gap (a := 1 / 2) (by norm_num)
      (sin_often_high.mono fun _ h => by linarith)

end CLRS.Growth
