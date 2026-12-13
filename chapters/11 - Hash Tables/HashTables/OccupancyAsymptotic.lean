import HashTables.Occupancy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-! # Threshold and expectation estimates for the largest bucket -/

open Finset
open scoped BigOperators

namespace CLRS.HashTables.Occupancy

/-- The strict elementary Stirling lower bound needed for the occupancy tail. -/
theorem factorial_log (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * Real.log k - k < Real.log k.factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      simp
    · have hkn : 0 < k := Nat.pos_of_ne_zero hz
      have hkp : 0 < (k : ℝ) := by exact_mod_cast hkn
      have hs : 0 < (k : ℝ) + 1 := by positivity
      have hratio : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp
      have hlog : Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
        rw [← Real.log_div hs.ne' hkp.ne', ← hratio]
        exact Real.log_le_sub_one_of_pos (div_pos hs hkp)
      have hd := (le_div_iff₀ hkp).mp hlog
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul hs.ne' (by positivity)]
      nlinarith [ih hkn]

theorem inv_factorial_lt (k : ℕ) (hk : 0 < k) :
    1 / (k.factorial : ℝ) < Real.exp k / (k : ℝ)^k := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he := Real.exp_lt_exp.mpr (factorial_log k hk)
  rw [Real.exp_sub, Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos kp,
    Real.rpow_natCast] at he
  have step := (div_lt_iff₀ (Real.exp_pos (k : ℝ))).1 he
  exact (div_lt_div_iff₀ (by positivity) (pow_pos kp _)).2 (by simpa [mul_comm] using step)

theorem load_probability_le_factorial (b : Fin n) (k : ℕ) :
    probability n (fun f => load f b = k) ≤ 1 / (k.factorial : ℝ) := by
  rw [load_probability]
  calc
    _ ≤ ((n.choose k * n^(n-k) : ℕ) : ℝ) / (n : ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.mul_le_mul_left (n.choose k) (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := count_tail_normalized n k (Fin.pos b)

theorem load_probability_stirling (b : Fin n) (k : ℕ) (hk : 0 < k) :
    probability n (fun f => load f b = k) < Real.exp k / (k : ℝ)^k :=
  (load_probability_le_factorial b k).trans_lt (inv_factorial_lt k hk)

/-- Uniform expectation split at an arbitrary maximum-chain threshold. -/
theorem mean_split (n k : ℕ) :
    meanMaximum n ≤ k * probability n (fun f => maximum f < k) +
      n * probability n (fun f => k ≤ maximum f) := by
  classical
  rw [meanMaximum, probability_filter, probability_filter, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = (∑ f ∈ univ.filter (fun f : Allocation n => maximum f < k), (maximum f : ℝ)) +
        (∑ f ∈ univ.filter (fun f : Allocation n => k ≤ maximum f), (maximum f : ℝ)) := by
      simpa only [not_lt] using
        (sum_filter_add_sum_filter_not univ (fun f : Allocation n => maximum f < k)
          (fun f => (maximum f : ℝ))).symm
    _ ≤ _ := add_le_add
      (calc
        _ ≤ ∑ _f ∈ univ.filter (fun f : Allocation n => maximum f < k), (k : ℝ) := by
          apply sum_le_sum
          intro f hf
          exact_mod_cast (mem_filter.mp hf).2.le
        _ = _ := by simp [mul_comm])
      (calc
        _ ≤ ∑ _f ∈ univ.filter (fun f : Allocation n => k ≤ maximum f), (n : ℝ) := by
          apply sum_le_sum
          intro f _
          exact_mod_cast maximum_le f
        _ = _ := by simp [mul_comm])

theorem probability_le_one (n : ℕ) (p : Allocation n → Prop) (hn : 0 < n) :
    probability n p ≤ 1 := by
  classical
  rw [probability_filter]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^n)).2
  rw [one_mul, ← Nat.cast_pow]
  exact_mod_cast
    (card_filter_le (univ : Finset (Allocation n)) p).trans_eq
      (by rw [card_univ, Fintype.card_pi_const, Fintype.card_fin])

theorem mean_threshold (n k : ℕ) (hn : 0 < n) :
    meanMaximum n ≤ k + (n : ℝ)^2 / (k.factorial : ℝ) := by
  calc
    _ ≤ (k : ℝ) * probability n (fun f => maximum f < k) +
        n * probability n (fun f => k ≤ maximum f) := mean_split n k
    _ ≤ (k : ℝ) * 1 + n * ((n : ℝ) / k.factorial) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (probability_le_one _ _ hn) (by positivity)
      · exact mul_le_mul_of_nonneg_left (maximum_tail n k hn) (by positivity)
    _ = _ := by ring


noncomputable def scale (n : ℕ) : ℝ := Real.log n / Real.log (Real.log n)

noncomputable def threshold (n : ℕ) : ℕ := ⌈16 * scale n⌉₊

theorem log_log_large {n : ℕ} (h : Real.exp (Real.exp 4) ≤ n) :
    4 ≤ Real.log (Real.log n) := by
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hh
  have hhh := Real.log_le_log (Real.exp_pos _) hh
  simpa only [Real.log_exp] using hhh

theorem log_large {n : ℕ} (h : Real.exp (Real.exp 4) ≤ n) :
    0 < Real.log n := by
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hh
  exact (Real.exp_pos _).trans_le hh

theorem scale_ge_one {n : ℕ} (h : Real.exp (Real.exp 4) ≤ n) : 1 ≤ scale n := by
  have hs : 0 < Real.log (Real.log n) := (by norm_num : (0 : ℝ) < 4).trans_le (log_log_large h)
  apply (le_div_iff₀ hs).2
  simpa only [one_mul] using Real.log_le_self (log_large h).le

theorem threshold_factorial {n k : ℕ} (h : Real.exp (Real.exp 4) ≤ n)
    (hk : threshold n ≤ k) : (n : ℝ)^3 < (k.factorial : ℝ) := by
  let y := Real.log n
  let s := Real.log y
  let u := Real.exp (s / 2)
  have hy : 0 < y := log_large h
  have hs4 : 4 ≤ s := log_log_large h
  have hs : 0 < s := by linarith
  have hu : 0 < u := Real.exp_pos _
  have husq : u * u = y := by
    change Real.exp (s/2) * Real.exp (s/2) = y
    rw [← Real.exp_add, show s / 2 + s / 2 = s by ring, Real.exp_log hy]
  have hsu : s ≤ 2 * u := by linarith [Real.add_one_le_exp (s/2)]
  have hul : u * s ≤ 2 * y := by
    calc
      _ ≤ u * (2 * u) := mul_le_mul_of_nonneg_left hsu hu.le
      _ = _ := by rw [← husq]; ring
  have hbase : 16 * y / s ≤ (k : ℝ) := by
    have hh := (Nat.le_ceil (16 * scale n)).trans (show (threshold n : ℝ) ≤ k by exact_mod_cast hk)
    simpa [scale, y, s, mul_div_assoc] using hh
  have huk : u ≤ (k : ℝ) := by
    apply le_trans _ hbase
    exact (le_div_iff₀ hs).2 (by linarith)
  have hkpos : 0 < (k : ℝ) := hu.trans_le huk
  have hlogk := Real.log_le_log hu huk
  change Real.log (Real.exp (s/2)) ≤ Real.log k at hlogk
  rw [Real.log_exp] at hlogk
  have hone : s/4 ≤ Real.log k - 1 := by linarith
  have hprod : 4 * y ≤ (k : ℝ) * (Real.log k - 1) := by
    have lhs := (div_le_iff₀ hs).1 hbase
    calc
      _ ≤ (k : ℝ) * (s / 4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hone hkpos.le
  have hexp : Real.exp (3 * y) < Real.exp ((k : ℝ) * Real.log k - k) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have eq : Real.exp (3 * y) = (n : ℝ)^3 := by
    have hn : 0 < (n : ℝ) := (Real.exp_pos _).trans_le h
    rw [mul_comm, ← Real.rpow_def_of_pos hn]
    exact Real.rpow_natCast _ 3
  rw [← eq]
  apply hexp.trans
  have hfact := Real.exp_lt_exp.mpr (factorial_log k (by exact_mod_cast hkpos))
  simpa [Real.exp_log (by positivity : 0 < (k.factorial : ℝ))] using hfact

theorem load_probability_below_cube {n k : ℕ} (h : Real.exp (Real.exp 4) ≤ n)
    (hk : threshold n ≤ k) (b : Fin n) :
    probability n (fun f => load f b = k) < 1 / (n : ℝ)^3 :=
  (load_probability_le_factorial b k).trans_lt
    (one_div_lt_one_div_of_lt (pow_pos (by exact_mod_cast (Fin.pos b)) _) (threshold_factorial h hk))

theorem maximum_tail_below_square {n k : ℕ} (h : Real.exp (Real.exp 4) ≤ n)
    (hk : threshold n ≤ k) :
    probability n (fun f => k ≤ maximum f) < 1 / (n : ℝ)^2 := by
  have hn : 0 < (n : ℝ) := (Real.exp_pos _).trans_le h
  calc
    _ ≤ (n : ℝ) / k.factorial := maximum_tail n k (by exact_mod_cast hn)
    _ < (n : ℝ) / (n : ℝ)^3 := div_lt_div_of_pos_left hn (by positivity) (threshold_factorial h hk)
    _ = _ := by field_simp; ring

theorem mean_log_log_bound {n : ℕ} (h : Real.exp (Real.exp 4) ≤ n) :
    meanMaximum n ≤ 18 * scale n := by
  have hn : 0 < (n : ℝ) := (Real.exp_pos _).trans_le h
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  have hscale := scale_ge_one h
  have hk : (threshold n : ℝ) < 16 * scale n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hf := threshold_factorial h (le_refl (threshold n))
  apply le_of_lt
  calc
    _ ≤ (threshold n : ℝ) + (n : ℝ)^2 / (threshold n).factorial :=
      mean_threshold n (threshold n) (by exact_mod_cast hn)
    _ < (threshold n : ℝ) + 1 / (n : ℝ) := by
      apply add_lt_add_left
      calc
        _ < (n : ℝ)^2 / (n : ℝ)^3 := div_lt_div_of_pos_left (by positivity) (by positivity) hf
        _ = _ := by field_simp; ring
    _ < 18 * scale n := by linarith [one_div_le_one_div_of_le zero_lt_one hn1]


theorem maximum_point_below_square {n k : ℕ} (h : Real.exp (Real.exp 4) ≤ n)
    (hk : threshold n ≤ k) :
    probability n (fun f => maximum f = k) < 1 / (n : ℝ)^2 := by
  apply lt_of_le_of_lt _ (maximum_tail_below_square h hk)
  rw [probability_filter, probability_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (by
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.ge⟩ :
    univ.filter (fun f : Allocation n => maximum f = k) ⊆
      univ.filter (fun f => k ≤ maximum f))

open Filter Asymptotics in
theorem mean_isBigO : meanMaximum =O[atTop] scale := by
  apply IsBigO.of_bound 18
  filter_upwards [eventually_ge_atTop ⌈Real.exp (Real.exp 4)⌉₊] with n hn
  have hn' := (Nat.le_ceil (Real.exp (Real.exp 4))).trans
    (by exact_mod_cast hn : (⌈Real.exp (Real.exp 4)⌉₊ : ℝ) ≤ n)
  rw [Real.norm_of_nonneg (by unfold meanMaximum; positivity),
    Real.norm_of_nonneg (zero_le_one.trans (scale_ge_one hn'))]
  exact mean_log_log_bound hn'

end CLRS.HashTables.Occupancy
