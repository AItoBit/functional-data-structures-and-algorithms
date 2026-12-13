import Mathlib.Algebra.BigOperators.Field
import Quick.Median
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! # Exact and limiting probabilities for rank bands -/
namespace CLRS.Quick.Median
open Filter Finset Topology
noncomputable section

def cumulative (n m : ℕ) : ℝ :=
  (m:ℝ)*(m-1)*(3*n-2*m-2)/6 / total n

theorem cumulative_exact {n m : ℕ} (hm : m ≤ n) :
    (∑ j ∈ range m, weight n j / total n) = cumulative n m := by
  rw [← sum_div,weight_sum hm,cumulative]

def centralMass (n l u : ℕ) : ℝ := cumulative n u - cumulative n l

theorem band_exact {n l u : ℕ} (hl : l ≤ u) (hu : u ≤ n) :
    (∑ j ∈ Ico l u, weight n j / total n) = centralMass n l u := by
  rw [centralMass, ← cumulative_exact hu, ← cumulative_exact (hl.trans hu)]
  have h := sum_range_add_sum_Ico (fun j => weight n j / total n) hl
  linarith

def cdf (x : ℝ) : ℝ := 3*x^2 - 2*x^3

theorem cumulative_limit {m : ℕ → ℕ} {u : ℝ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ)/n) atTop (𝓝 u)) :
    Tendsto (fun n => cumulative n (m n)) atTop (𝓝 (cdf u)) := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have three : Tendsto (fun _ : ℕ => (3:ℝ)) atTop (𝓝 3) := tendsto_const_nhds
  have two := inv.const_mul 2
  have mx := hm.mul ((hm.sub inv).mul (three.sub ((hm.const_mul 2).add two)))
  have den := (one.sub inv).mul (one.sub two)
  have H := mx.div den (by norm_num)
  convert H.congr' ?_ using 1
  · unfold cdf; ring_nf
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have e : (n:ℝ) ≠ 0 := by positivity
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have e1 : (n:ℝ)-1 ≠ 0 := by linarith
    have e2 : (n:ℝ)-2 ≠ 0 := by linarith
    unfold cumulative total
    field_simp
    ring

theorem band_limit {l u : ℕ → ℕ} {a b : ℝ}
    (hl : Tendsto (fun n : ℕ => (l n : ℝ)/n) atTop (𝓝 a))
    (hu : Tendsto (fun n : ℕ => (u n : ℝ)/n) atTop (𝓝 b)) :
    Tendsto (fun n => centralMass n (l n) (u n)) atTop (𝓝 (cdf b-cdf a)) :=
  (cumulative_limit hu).sub (cumulative_limit hl)

/-- The finite rounding convention may shift endpoints by a bounded amount. -/
theorem rank_limit {m : ℕ → ℕ} {a C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |(m n:ℝ) - a*n| ≤ C) :
    Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 a) := by
  have hh := tendsto_one_div_atTop_nhds_zero_nat
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ha.sub (hh.const_mul C)) (by simpa using ha.add (hh.const_mul C))
  · filter_upwards [h,eventually_gt_atTop 0] with n hn hp
    have e : (0:ℝ) < n := by exact_mod_cast hp
    rw [le_div_iff₀ e,sub_mul,mul_assoc,inv_mul_cancel₀ e.ne',mul_one]
    linarith [(abs_le.mp hn).1]
  · filter_upwards [h,eventually_gt_atTop 0] with n hn hp
    have e : (0:ℝ) < n := by exact_mod_cast hp
    rw [div_le_iff₀ e,add_mul,mul_assoc,inv_mul_cancel₀ e.ne',mul_one]
    linarith [(abs_le.mp hn).2]

theorem floor_rank_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊a*(n:ℝ)⌋₊:ℝ)/n) atTop (𝓝 a) := by
  apply rank_limit (C:=1)
  filter_upwards with n
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (a*(n:ℝ))],
    by linarith [Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))]⟩

/-- Exercise 7.4-6. For α ≤ 1/2, at least as balanced as an α split means
a limiting pivot quantile in [α,1−α]. -/
theorem balanced_limit {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    Tendsto (fun n => centralMass n ⌊a*(n:ℝ)⌋₊ ⌊(1-a)*(n:ℝ)⌋₊)
      atTop (𝓝 (1 - 6*a^2 + 4*a^3)) := by
  convert band_limit (floor_rank_limit ha) (floor_rank_limit (show 0 ≤ 1-a by linarith)) using 1
  unfold cdf
  ring_nf

/-- Problem 7-5(c). The ordinary pivot has limiting central probability
1/3 and the median of three has limiting probability 13/27. -/
theorem good_limit :
    Tendsto (fun n => centralMass n ⌊(1/3:ℝ)*(n:ℝ)⌋₊ ⌊(2/3:ℝ)*(n:ℝ)⌋₊)
      atTop (𝓝 (13/27)) := by
  convert band_limit (floor_rank_limit (show (0:ℝ) ≤ 1/3 by norm_num))
    (floor_rank_limit (show (0:ℝ) ≤ 2/3 by norm_num)) using 1
  norm_num [cdf]


def centralRank (n : ℕ) := (n-1)/2

theorem central_rank_limit :
    Tendsto (fun n : ℕ => (centralRank n:ℝ)/n) atTop (𝓝 (1/2)) := by
  apply rank_limit (C:=1)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh : n ≤ 2*centralRank n+2 ∧ 2*centralRank n+1 ≤ n := by unfold centralRank; omega
  have a : (n:ℝ) ≤ 2*centralRank n+2 := by exact_mod_cast hh.1
  have b : 2*(centralRank n:ℝ)+1 ≤ n := by exact_mod_cast hh.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Ratio to ordinary uniform pivot probability at the middle rank. -/
theorem median_gain :
    Tendsto (fun n : ℕ => n * (weight n (centralRank n) / total n)) atTop (𝓝 (3/2)) := by
  have z := central_rank_limit
  have z₀ := tendsto_one_div_atTop_nhds_zero_nat
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have e := ((z.mul ((one.sub z₀).sub z)).const_mul 6).div
    ((one.sub z₀).mul (one.sub (z₀.const_mul 2))) (by norm_num)
  convert e.congr' ?_ using 1
  · norm_num
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have h : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (n:ℝ) ≠ 0 := by linarith
    have h1 : (n:ℝ)-1 ≠ 0 := by linarith
    have h2 : (n:ℝ)-2 ≠ 0 := by linarith
    unfold weight total
    field_simp
    ring

def ordinaryBand (n l u : ℕ) : ℝ := ((u:ℝ)-l)/n

theorem ordinary_good_limit :
    Tendsto (fun n => ordinaryBand n ⌊(1/3:ℝ)*(n:ℝ)⌋₊ ⌊(2/3:ℝ)*(n:ℝ)⌋₊)
      atTop (𝓝 (1/3)) := by
  have h := (floor_rank_limit (show (0:ℝ) ≤ 2/3 by norm_num)).sub
    (floor_rank_limit (show (0:ℝ) ≤ 1/3 by norm_num))
  simpa only [ordinaryBand,sub_div,show (2/3:ℝ)-1/3=1/3 by norm_num] using h

theorem good_gain :
    Tendsto (fun n => centralMass n ⌊(1/3:ℝ)*(n:ℝ)⌋₊ ⌊(2/3:ℝ)*(n:ℝ)⌋₊ /
      ordinaryBand n ⌊(1/3:ℝ)*(n:ℝ)⌋₊ ⌊(2/3:ℝ)*(n:ℝ)⌋₊)
      atTop (𝓝 (13/9)) := by
  convert good_limit.div ordinary_good_limit (by norm_num) using 1; norm_num

end
theorem balanced_all {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    let b := min a (1-a)
    Tendsto (fun n => centralMass n ⌊b*(n:ℝ)⌋₊ ⌊(1-b)*(n:ℝ)⌋₊)
      atTop (𝓝 (1 - 6*b^2 + 4*b^3)) := by
  apply balanced_limit
  · exact le_min ha.le (sub_nonneg.mpr hb.le)
  · rcases le_total a (1/2) with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

end CLRS.Quick.Median
