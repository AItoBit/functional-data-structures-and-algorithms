import Quick.MedianLimit
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # Expected comparison cost with a cutoff

Below the cutoff the partition phase does no work. Each admissible
pivot rank has the same probability and has recurrence toll n−1. -/
namespace CLRS.Quick.Hybrid
open Finset
noncomputable section

def mean (k : ℕ) (n : ℕ) : ℝ :=
  if n < k ∨ n ≤ 1 then 0
  else (n:ℝ)-1 + (2/(n:ℝ)) * ∑ i ∈ (range n).attach, mean k i.val
termination_by n
decreasing_by exact mem_range.mp i.property

theorem mean_base {k n : ℕ} (h : n < k) : mean k n = 0 := by
  rw [mean,if_pos (Or.inl h)]

theorem mean_step {k n : ℕ} (hk : 2 ≤ k) (h : k ≤ n) :
    mean k n = (n:ℝ)-1 + (2/(n:ℝ)) * ∑ i ∈ range n, mean k i := by
  rw [mean,if_neg (by omega),sum_attach]

theorem at_cutoff {k : ℕ} (hk : 2 ≤ k) : mean k k = (k:ℝ)-1 := by
  rw [mean_step hk le_rfl]
  rw [sum_eq_zero (fun i hi => mean_base (mem_range.mp hi))]
  ring

theorem increment {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    mean k (n+1) / ((n:ℝ)+2) - mean k n / ((n:ℝ)+1) =
      2*n / (((n:ℝ)+1)*((n:ℝ)+2)) := by
  rw [mean_step hk (show k ≤ n+1 by omega),sum_range_succ, Nat.cast_add,Nat.cast_one]
  rw [mean_step hk hn]
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp
  ring

theorem log_step {n : ℕ} (hn : 0 < n) :
    1 / ((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log n := by
  have h : (0:ℝ) < n := by positivity
  have p := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  rw [Real.log_div h.ne' (by positivity)] at p
  have e : (n:ℝ)/(n+1) - 1 = -(1/(n+1)) := by field_simp
  linarith

theorem normalized_bound {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    mean k n / ((n:ℝ)+1) ≤ 1 + 2*(Real.log n - Real.log k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [at_cutoff hk, sub_self,mul_zero,add_zero]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  | succ n hn ih =>
    have inc := increment hk hn
    have H := log_step (show 0 < n by omega)
    have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e : 2*(n:ℝ)/((n+1)*(n+2)) ≤ 2*(1/(n+1)) := by
      rw [mul_one_div, mul_comm ((n:ℝ)+1) ((n:ℝ)+2), ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
        (by linarith)) (by positivity)
    rw [Nat.cast_succ]
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith

theorem expected_bound {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    mean k n ≤ ((n:ℝ)+1) * (1+2*Real.log ((n:ℝ)/k)) := by
  have h₁ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₂ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [Real.log_div h₁.ne' h₂.ne',mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (normalized_bound hk hn)


theorem combined_bound {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (finish : ℝ) (hf : finish ≤ n + k*(n:ℝ)) :
    mean k n + finish ≤ 3 * ((n:ℝ)*k + n*Real.log ((n:ℝ)/k)) := by
  have E := expected_bound hk hn
  have kn : (k:ℝ) ≤ n := by exact_mod_cast hn
  have two : (2:ℝ) ≤ k := by exact_mod_cast hk
  have l : 0 ≤ Real.log ((n:ℝ)/k) := Real.log_nonneg ((le_div_iff₀ (by linarith)).mpr (by simpa))
  have a := mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) l
  have b := mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (k:ℝ)-2 by linarith)
  nlinarith

/-- The proxy n k + n log(n/k) is minimized at k=1 over 1 ≤ k ≤ n.
The actual constants can favor a larger fixed cutoff. -/
theorem proxy_min {n k : ℝ} (hn : 0 < n) (hk : 1 ≤ k) :
    n + n*Real.log n ≤ n*k + n*Real.log (n/k) := by
  have p : 0 < k := zero_lt_one.trans_le hk
  have h := Real.log_le_sub_one_of_pos p
  have e := mul_le_mul_of_nonneg_left h hn.le
  rw [Real.log_div hn.ne' p.ne']
  linarith

end
end CLRS.Quick.Hybrid
