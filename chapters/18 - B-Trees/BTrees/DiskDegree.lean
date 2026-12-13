import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! §18.2-7. The smooth model replaces the integer tree height by
`log n / log t`, so the factor `log n` can be dropped when minimizing. -/

namespace CLRS.BTrees.DiskDegree

open Real

noncomputable def cost (a b t : ℝ) := (a+b*t) / log t

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y ≤ log x + (y-x)/x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', sub_div, div_self hx.ne'] at *
  linarith

theorem tangent_optimal {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 1 < x) (hy : 1 < y)
    (h : (a+b*x-b*x*log x) * (y-x) ≤ 0) : cost a b x ≤ cost a b y := by
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  have T := mul_le_mul_of_nonneg_left (log_tangent xpos ypos)
    (show 0 ≤ a+b*x by positivity)
  have T' := mul_le_mul_of_nonneg_right T xpos.le
  have eq : x * ((y-x)/x) = y-x := by field_simp
  have hdist : (log x+(y-x)/x)*x = log x*x+(y-x) := by
    rw [add_mul, mul_comm ((y-x)/x), eq]
  simp only [mul_assoc, hdist] at T'
  unfold cost
  apply (div_le_div_iff₀ (log_pos hx) (log_pos hy)).2
  apply le_of_mul_le_mul_right _ xpos
  nlinarith only [T',h]

/-- At the stationarity equation, the tangent bound proves global
optimality of the continuous degree whenever that degree exceeds one. -/
theorem critical_optimal {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 1 < x) (hy : 1 < y)
    (stationary : b*x*log x = a+b*x) : cost a b x ≤ cost a b y := by
  apply tangent_optimal ha hb hx hy
  rw [stationary, sub_self, zero_mul]

private theorem log128 : log (128 : ℝ) = 7*log 2 := by
  rw [show (128:ℝ) = 2^7 by norm_num, log_pow]
  norm_num

private theorem log129_hi : log (129 : ℝ) < 629/129 := by
  have h := log_tangent (x:=128) (y:=129) (by norm_num) (by norm_num)
  rw [log128] at h
  linarith only [h, log_two_lt_d9]

private theorem log129_lo : 4.85980 < log (129 : ℝ) := by
  have h := le_log_one_add_of_nonneg (x := 1/128) (by norm_num)
  rw [show (1:ℝ)+1/128 = 129/128 by norm_num, log_div (by norm_num) (by norm_num), log128] at h
  linarith only [h, log_two_gt_d9]

private theorem log130_lo : 630/130 < log (130 : ℝ) := by
  have h := le_log_one_add_of_nonneg (x := 2/128) (by norm_num)
  rw [show (1:ℝ)+2/128 = 130/128 by norm_num, log_div (by norm_num) (by norm_num), log128] at h
  linarith only [h, log_two_gt_d9]

private theorem log_step : 629*log (130/129 : ℝ) < 4.85980 := by
  have h := abs_log_sub_add_sum_range_le (x := -(1/129:ℝ)) (by rw [abs_neg,abs_of_pos (by norm_num)]; norm_num) 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/129)] at h
  norm_num at h
  have u := (abs_le.mp h).2
  linarith only [u]

private theorem compares_neighbors : cost 500 1 129 ≤ cost 500 1 130 := by
  have s := log_step
  rw [log_div (by norm_num) (by norm_num)] at s
  unfold cost
  apply (div_le_div_iff₀ (log_pos (by norm_num)) (log_pos (by norm_num))).2
  linarith only [s,log129_lo]

/-- In units of ten microseconds, the constants are `a = 500` and `b = 1`.
Degree 129 minimizes the smooth search-time model over all legal
integer degrees. -/
theorem example_optimal (t : ℕ) (ht : 2 ≤ t) :
    cost 500 1 129 ≤ cost 500 1 t := by
  have hy : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  by_cases small : t ≤ 129
  · have hs : (t:ℝ) ≤ 129 := by exact_mod_cast small
    apply tangent_optimal (by norm_num) (by norm_num) (by norm_num) hy
    apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hs)
    linarith only [log129_hi]
  · have hs : (130:ℝ) ≤ t := by exact_mod_cast (show 130≤t by omega)
    apply compares_neighbors.trans
    apply tangent_optimal (by norm_num) (by norm_num) (by norm_num) hy
    apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hs)
    linarith only [log130_lo]

end CLRS.BTrees.DiskDegree
