import Quick.ExpectRates
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The pivot-rank recurrence for the comparison charge and the logarithmic
sum bound used in the alternative analysis of Problem 7-3. -/
namespace CLRS.Quick.Expect
open Finset Filter Real Asymptotics
noncomputable section

theorem pivot_probability {n : ℕ} (i : Fin n) :
    mean (first univ i) = 1 / (n:ℝ) := by
  simpa using first_probability (mem_univ i)

/-- The exact comparison version of the recurrence. The toll is n−1 for
a nonempty call because it tests every key other than the pivot. -/
theorem weighted_recurrence (n : ℕ) :
    (n:ℝ)*cost n = 2*(∑ q ∈ range n, cost q) + n*((n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,cost_step,Nat.cast_succ]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have e : ((n:ℝ)+1) * harmonic (n+1) = ((n:ℝ)+1)*harmonic n + 1 := by
      rw [harmonic_succ,mul_add]
      field_simp
    nlinarith [cost_closed n]

theorem recurrence {n : ℕ} (hn : 0 < n) :
    cost n = 2/(n:ℝ)*(∑ q ∈ range n, cost q) + ((n:ℝ)-1) := by
  have e := weighted_recurrence n
  have h : (n:ℝ) ≠ 0 := by positivity
  apply (mul_left_cancel₀ h)
  calc
    _ = _ := e
    _ = _ := by field_simp; ring

/-- Linear tolls of any fixed weight and fixed constant overhead per key
have a unique mean recurrence when the two trivial sizes cost zero.
This also gives the lower time bound whenever a comparison costs a unit. -/
theorem recurrence_unique (E : ℕ → ℝ)
    (base : E 0 = 0)
    (step : ∀ n > 0, E n = 2/(n:ℝ)*(∑ q ∈ range n, E q) + ((n:ℝ)-1)) :
    E = cost := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h,base,cost_zero]
    rw [step n (Nat.pos_of_ne_zero h), recurrence (Nat.pos_of_ne_zero h)]
    congr 2
    exact sum_congr rfl fun q hq => ih q (mem_range.mp hq)

private theorem sum_nat (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- Equation (7.7) for positive nontrivial inputs. The inequality includes
the rounding slack for both odd and even n. -/
theorem logarithmic_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Ico 2 n, (k:ℝ)*logb 2 k) ≤ (n:ℝ)^2*logb 2 n/2-(n:ℝ)^2/8 := by
  let m := n / 2
  have hp : (0:ℝ) < n := by positivity
  have hbase : (1:ℝ)<2 := by norm_num
  have hl : 1 ≤ logb 2 n := by
    have e := logb_le_logb_of_le hbase (by norm_num : (0:ℝ)<2)
      (by exact_mod_cast hn : (2:ℝ) ≤ n)
    rwa [logb_self_eq_one hbase] at e
  have hsub : range (m+1) ⊆ range n := range_mono (by unfold m; omega)
  have he (k : ℕ) (hk : k ∈ range n) :
      (k:ℝ)*logb 2 k ≤ (k:ℝ)*logb 2 n - (if k ∈ range (m+1) then (k:ℝ) else 0) := by
    by_cases hz : k = 0
    · simp [hz]
    have hkp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hz
    by_cases h : k ∈ range (m+1)
    · rw [if_pos h]
      have h' : (2:ℝ)*k ≤ n := by
        exact_mod_cast (show 2*k ≤ n by have := mem_range.mp h; unfold m at *; omega)
      have e := logb_le_logb_of_le hbase (by positivity) h'
      rw [logb_mul (by norm_num : (2:ℝ) ≠ 0) hkp.ne',logb_self_eq_one hbase] at e
      nlinarith [mul_le_mul_of_nonneg_left e hkp.le]
    · rw [if_neg h,sub_zero]
      exact mul_le_mul_of_nonneg_left
        (logb_le_logb_of_le hbase hkp (by exact_mod_cast (mem_range.mp hk).le)) hkp.le
  have e := sum_le_sum he
  rw [sum_sub_distrib,← sum_mul,← sum_filter] at e
  have hf : (range n).filter (fun k => k ∈ range (m+1)) = range (m+1) := by
    ext x; exact ⟨fun h => (mem_filter.mp h).2,fun hx => mem_filter.mpr ⟨hsub hx,hx⟩⟩
  rw [hf,sum_nat,sum_nat] at e
  have range_eq : (∑ k ∈ Ico 2 n, (k:ℝ)*logb 2 k) =
      ∑ k ∈ range n, (k:ℝ)*logb 2 k := by
    rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _
      (show 0 ≤ 2 by omega) hn]
    norm_num [show Ico 0 2 = {0,1} by decide]
  rw [range_eq]
  have hm : (n:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast (show n ≤ 2*m+1 by unfold m; omega)
  have hh : (n:ℝ)^2 ≤ (2*(m:ℝ)+1)^2 := by gcongr
  push_cast at e
  nlinarith [mul_le_mul_of_nonneg_right hl hp.le]


/-- Substitute an n log n bound directly into the recurrence with any
linear upper bound on the nonrecursive charge. -/
theorem substitution_upper (E : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (base0 : E 0 ≤ 0) (base1 : E 1 ≤ 0)
    (step : ∀ (n : ℕ), n ≥ 2 → E n ≤ 2/(n:ℝ)*(∑ q ∈ Ico 2 n, E q) + c*n) :
    ∀ n : ℕ, E n ≤ 4*c*(n*logb 2 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hp : (0:ℝ) < n := by positivity
      have hh := sum_le_sum (s:=Ico 2 n) (fun q hq => ih q (mem_Ico.mp hq).2)
      rw [← mul_sum] at hh
      have hb := logarithmic_sum hn
      calc
        _ ≤ _ := step n hn
        _ ≤ 2/(n:ℝ)*(4*c*((n:ℝ)^2*logb 2 n/2-(n:ℝ)^2/8)) + c*n :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (hh.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (by positivity)) _
        _ = _ := by field_simp; ring
    · have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> simp [base0,base1]

theorem cost_one : cost 1 = 0 := by norm_num [cost_closed,harmonic]

theorem recurrence_Ico {n : ℕ} (hn : 2 ≤ n) :
    cost n = 2/(n:ℝ)*(∑ q ∈ Ico 2 n, cost q) + ((n:ℝ)-1) := by
  rw [recurrence (by omega : 0 < n)]
  rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _
    (show 0 ≤ 2 by omega) hn]
  norm_num [show Ico 0 2 = {0,1} by decide,cost_zero,cost_one]

theorem cost_upper_substitution (n : ℕ) : cost n ≤ 4*(n*logb 2 n) := by
  simpa using substitution_upper cost 1 zero_le_one cost_zero.le cost_one.le
    (fun n hn => by rw [recurrence_Ico hn, one_mul]; linarith) n


/-- The comparison recurrence supplies the lower bound for any toll
at least c times the comparison count of a single partition. -/
theorem substitution_lower (E : ℕ → ℝ) (c : ℝ)
    (base0 : 0 ≤ E 0) (base1 : 0 ≤ E 1)
    (step : ∀ (n : ℕ), n ≥ 2 → 2/(n:ℝ)*(∑ q ∈ Ico 2 n, E q) + c*((n:ℝ)-1) ≤ E n) :
    ∀ n : ℕ, c*cost n ≤ E n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hsum := sum_le_sum (s:=Ico 2 n) (fun q hq => ih q (mem_Ico.mp hq).2)
      rw [← mul_sum] at hsum
      rw [recurrence_Ico hn,mul_add,mul_left_comm]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _).trans (step n hn)
    · have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> simp [cost_zero,cost_one,base0,base1]

/-- Problem 7-3(e) in the usual unit-charge model for nontrivial calls.
The toll can vary with n between uniform positive linear bounds. -/
theorem linear_toll_theta (E toll : ℕ → ℝ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (base0 : E 0 = 0) (base1 : E 1 = 0)
    (step : ∀ (n : ℕ), n ≥ 2 → E n = 2/(n:ℝ)*(∑ q ∈ Ico 2 n, E q) + toll n)
    (bound : ∀ (n : ℕ), n ≥ 2 → c*((n:ℝ)-1) ≤ toll n ∧ toll n ≤ C*n) :
    E =Θ[atTop] (fun n : ℕ => n*log n) := by
  have hu := substitution_upper E C hC base0.le base1.le
    (fun n hn => by rw [step n hn]; exact add_le_add_left (bound n hn).2 _)
  have hl := substitution_lower E c base0.ge base1.ge
    (fun n hn => by rw [step n hn]; exact add_le_add_left (bound n hn).1 _)
  have hn : ∀ n, 0 ≤ cost n := fun n => cost_zero ▸ cost_mono (Nat.zero_le n)
  constructor
  · apply IsBigO.of_bound (4*C/log 2)
    filter_upwards [eventually_ge_atTop 2] with n h
    have e : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.norm_of_nonneg ((mul_nonneg hc.le (hn n)).trans (hl n)),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg e))]
    convert hu n using 1
    rw [logb]
    ring
  · refine (cost_theta.2.trans ?_)
    apply IsBigO.of_bound c⁻¹
    filter_upwards with n
    rw [Real.norm_of_nonneg (hn n),Real.norm_of_nonneg ((mul_nonneg hc.le (hn n)).trans (hl n))]
    rw [le_inv_mul_iff₀ hc]; exact hl n


end
end CLRS.Quick.Expect
