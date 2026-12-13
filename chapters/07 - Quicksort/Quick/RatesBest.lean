import Quick.Rates

/-! # Exact integer halves in the best-case split model -/
namespace CLRS.Quick.Rates
open Filter Asymptotics Real

def evenTree (n : ℕ) : Tree :=
  if n = 0 then .empty else .split (evenTree (n/2)) (evenTree (n-1-n/2))
termination_by n
decreasing_by all_goals omega

theorem even_size (n : ℕ) : size (evenTree n) = n := by
  rw [evenTree]
  split
  · next h => simp [h,size]
  · next h =>
    simp only [size,even_size (n/2),even_size (n-1-n/2)]
    omega
termination_by n
decreasing_by all_goals omega

theorem even_upper (n : ℕ) : cost (evenTree n) ≤ n * Nat.log 2 n := by
  rw [evenTree]
  split
  · simp [cost]
  · next h =>
    by_cases h₁ : n = 1
    · simp [h₁,cost,evenTree,size]
    have hn : 2 ≤ n := by omega
    let j := n/2
    let k := n-1-n/2
    have le : k ≤ j := by unfold j k; omega
    have ild := even_upper (n/2)
    have ird := even_upper (n-1-n/2)
    change cost (evenTree j) ≤ j * Nat.log 2 j at ild
    change cost (evenTree k) ≤ k * Nat.log 2 k at ird
    have er := ird.trans (Nat.mul_le_mul_left k (Nat.log_mono_right le))
    simp only [cost,even_size]
    change cost (evenTree j) + cost (evenTree k) + (j+k) ≤ _
    have H := Nat.add_le_add_right (Nat.add_le_add ild er) (j+k)
    rw [← Nat.add_mul,← Nat.mul_succ] at H
    change _ ≤ (j+k)*(Nat.log 2 (n/2)+1) at H
    rw [← Nat.log_of_one_lt_of_le (by decide : 1 < 2) hn] at H
    exact H.trans (Nat.mul_le_mul_right _ (by unfold j k; omega))
termination_by n
decreasing_by all_goals omega

theorem even_theta : (fun n : ℕ => (cost (evenTree n):ℝ)) =Θ[atTop]
    (fun n : ℕ => (n:ℝ)*log n) := by
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  constructor
  · apply IsBigO.of_bound (log 2)⁻¹
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0:ℝ) < n := by positivity
    have he := even_upper n
    have e : (cost (evenTree n):ℝ) ≤ n * Nat.log 2 n := by exact_mod_cast he
    have h := mul_le_mul_of_nonneg_left (Real.natLog_le_logb n 2)
      (Nat.cast_nonneg (α:=ℝ) n)
    rw [logb] at h
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg
      (mul_nonneg hp.le (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))]
    exact e.trans (h.trans_eq (by ring_nf))
  · apply IsBigO.of_bound (2*log 2)
    filter_upwards [eventually_ge_atTop 64] with n hn
    have h := best_lower (evenTree n) (by rwa [even_size])
    rw [even_size] at h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg hn')),
      Real.norm_of_nonneg (by positivity)]
    exact h

end CLRS.Quick.Rates
