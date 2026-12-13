import SearchTrees.RandomHeight
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Asymptotics.Defs

namespace CLRS.SearchTrees.RandomHeight

open Finset RandomFubini
open scoped BigOperators Nat

noncomputable def edgeHeight (n : ℕ) (u : Code n) : ℝ := (levels n u - 1 : ℕ)

noncomputable def averageHeight (n : ℕ) : ℝ := mean (edgeHeight n)

theorem exp_height_eq (n : ℕ) (h : 0 < n) (u : Code n) :
    Real.exp (Real.log 2 * edgeHeight n u) = expHeight n u := by
  rw [expHeight, if_neg h.ne', edgeHeight, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem height_jensen (n : ℕ) (h : 0 < n) :
    Real.exp (Real.log 2 * averageHeight n) ≤ meanExp n := by
  have hc : (0 : ℝ) < Fintype.card (Code n) := by
    exact_mod_cast Fintype.card_pos
  let w : Code n → ℝ := fun _ => (Fintype.card (Code n) : ℝ)⁻¹
  have hw : ∑ i : Code n, w i = 1 := by simp [w, hc.ne']
  have J := convex_two_pow.map_sum_le (t := (univ : Finset (Code n))) (w := w)
    (p := edgeHeight n) (fun i _ => inv_nonneg.mpr hc.le) hw (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul, exp_height_eq n h, w, ← mul_sum] at J
  simpa only [averageHeight, meanExp, mean, div_eq_inv_mul] using J

theorem meanExp_cube (n : ℕ) : meanExp n ≤ ((n : ℝ)+3)^3 := by
  have hp : (((n+3).choose 3 : ℕ) : ℝ) ≤ ((n : ℝ)+3)^3 := by
    exact_mod_cast Nat.choose_le_pow (n+3) 3
  exact (meanExp_bound n).trans (by linarith [show (0:ℝ) ≤ ((n:ℝ)+3)^3 by positivity])

theorem averageHeight_bound (n : ℕ) (h : 0 < n) :
    averageHeight n ≤ 3 * Real.log (n+3) / Real.log 2 := by
  have hp : (0 : ℝ) < (n : ℝ)+3 := by positivity
  have he := (height_jensen n h).trans (meanExp_cube n)
  have hl := Real.log_le_log (Real.exp_pos (Real.log 2 * averageHeight n)) he
  rw [Real.log_exp, Real.log_pow] at hl
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  rw [mul_comm (averageHeight n)]
  norm_num at hl
  exact hl

theorem averageHeight_nonneg (n : ℕ) : 0 ≤ averageHeight n := by
  unfold averageHeight mean edgeHeight
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem averageHeight_isBigO :
    averageHeight =O[Filter.atTop] (fun n : ℕ => Real.log n) := by
  refine Asymptotics.IsBigO.of_bound (6 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have p := averageHeight_bound n (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (averageHeight_nonneg n),
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  have e : (n:ℝ) + 3 ≤ (n:ℝ)^2 := by nlinarith
  have g := Real.log_le_log (show (0:ℝ) < (n:ℝ)+3 by positivity) e
  rw [Real.log_pow] at g
  apply p.trans
  rw [div_mul_eq_mul_div]
  norm_num at g
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

end CLRS.SearchTrees.RandomHeight
