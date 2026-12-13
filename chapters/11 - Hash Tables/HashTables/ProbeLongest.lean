import HashTables.ProbeProbability
import Mathlib.Data.Nat.Log

open Finset
open scoped BigOperators

namespace CLRS.HashTables.Probes

theorem half_full_insertion_tail {m n : ℕ} (h : 2*n ≤ m) (i : Fin n) (k : ℕ) :
    occupiedPrefix m i k ≤ (1/2 : ℝ)^k := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := i.isLt; omega)
  have hc : (i.val : ℝ) / m ≤ 1/2 := by
    apply (div_le_iff₀ hm).mpr
    have hh : 2 * (n : ℝ) ≤ m := by exact_mod_cast h
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    linarith
  exact (occupiedPrefix_geometric (by have := i.isLt; omega) k).trans
    (pow_le_pow_left₀ (by positivity) hc k)

theorem one_half_clog {n : ℕ} (hn : 0 < n) :
    (1/2 : ℝ)^(2 * Nat.clog 2 n) ≤ 1/(n:ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (n : ℝ) ≤ (2:ℝ)^(Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  rw [div_pow, one_pow, Nat.mul_comm 2 (Nat.clog 2 n), pow_mul]
  have hsq := pow_le_pow_left₀ hn'.le hc 2
  exact one_div_le_one_div_of_le (by positivity) hsq

theorem insertion_log_tail {m n : ℕ} (h : 2*n ≤ m) (i : Fin n) :
    occupiedPrefix m i (2*Nat.clog 2 n) ≤ 1/(n:ℝ)^2 :=
  (half_full_insertion_tail h i _).trans (one_half_clog (Nat.zero_lt_of_lt i.isLt))

/-- Using the integer floor logarithm gives a threshold no larger than
the real logarithm in the exercise, at a constant factor in the tail bound. -/
theorem one_half_floor_log {n : ℕ} (hn : 0 < n) :
    (1/2 : ℝ)^(2 * Nat.log 2 n) ≤ 4/(n:ℝ)^2 := by
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n : ℝ) < (2:ℝ)^((Nat.log 2 n).succ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hc
  have hp : (0 : ℝ) < (2:ℝ)^Nat.log 2 n := by positivity
  have inv : 1/((2:ℝ)^Nat.log 2 n) ≤ 2/(n:ℝ) := by
    rw [div_le_div_iff₀ hp npos]
    simpa [mul_comm] using hc.le
  rw [div_pow, one_pow, Nat.mul_comm 2 (Nat.log 2 n), pow_mul]
  simpa only [div_pow, one_pow, show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (by positivity) inv 2

theorem insertion_floor_log_tail {m n : ℕ} (h : 2*n ≤ m) (i : Fin n) :
    occupiedPrefix m i (2*Nat.log 2 n) ≤ 4/(n:ℝ)^2 :=
  (half_full_insertion_tail h i _).trans (one_half_floor_log (Nat.zero_lt_of_lt i.isLt))

section Ensemble

variable {Ω : Type*} [Fintype Ω]

/-- Probability of the event that the probe count exceeds `k`. -/
noncomputable def above (weight : Ω → ℝ) (cost : Ω → ℕ) (k : ℕ) : ℝ :=
  ∑ w, if k < cost w then weight w else 0

/-- Expected cost of a probe count on the same finite ensemble. -/
noncomputable def expectation (weight : Ω → ℝ) (cost : Ω → ℕ) : ℝ :=
  ∑ w, weight w * (cost w : ℝ)

def longest (cost : Fin n → Ω → ℕ) (w : Ω) : ℕ :=
  univ.sup (fun i => cost i w)

omit [Fintype Ω] in
theorem longest_le {cost : Fin n → Ω → ℕ} {m : ℕ}
    (h : ∀ i w, cost i w ≤ m) (w : Ω) : longest cost w ≤ m :=
  Finset.sup_le (fun i _ => h i w)

theorem above_le_one {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (normalized : ∑ w, weight w = 1) (cost : Ω → ℕ) (k : ℕ) :
    above weight cost k ≤ 1 := by
  rw [← normalized]
  exact sum_le_sum (fun w _ => by split <;> simp [nonneg w])

theorem longest_union {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (cost : Fin n → Ω → ℕ) (k : ℕ) :
    above weight (longest cost) k ≤ ∑ i, above weight (cost i) k := by
  classical
  unfold above
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases hk : k < longest cost w
  · have hh : ∃ i : Fin n, k < cost i w := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sup_le (fun i _ => h i))) hk
    obtain ⟨i,hi⟩ := hh
    simp only [if_pos hk]
    calc
      weight w = (if k < cost i w then weight w else 0) := (if_pos hi).symm
      _ ≤ ∑ j : Fin n, if k < cost j w then weight w else 0 :=
        single_le_sum (f := fun j : Fin n => if k < cost j w then weight w else 0)
          (fun j _ => by dsimp; split <;> simp [nonneg w]) (mem_univ i)
  · simp only [if_neg hk]
    apply sum_nonneg
    intro i _
    split <;> simp [nonneg w]

theorem longest_geometric {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (cost : Fin n → Ω → ℕ)
    (marginal : ∀ i k, above weight (cost i) k ≤ (1/2:ℝ)^k) (k : ℕ) :
    above weight (longest cost) k ≤ (n:ℝ)*(1/2:ℝ)^k := by
  exact (longest_union nonneg cost k).trans
    (by simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => marginal i k))

theorem longest_log_tail {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (cost : Fin n → Ω → ℕ) (hn : 0 < n)
    (marginal : ∀ i k, above weight (cost i) k ≤ (1/2:ℝ)^k) :
    above weight (longest cost) (2*Nat.clog 2 n) ≤ 1/(n:ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (longest_geometric nonneg cost marginal _).trans ?_
  calc
    (n:ℝ)*(1/2:ℝ)^(2*Nat.clog 2 n) ≤ (n:ℝ) * (1/(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (one_half_clog hn) hn'.le
    _ = 1/(n:ℝ) := by field_simp; ring

theorem longest_floor_log_tail {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (cost : Fin n → Ω → ℕ) (hn : 0 < n)
    (marginal : ∀ i k, above weight (cost i) k ≤ (1/2:ℝ)^k) :
    above weight (longest cost) (2*Nat.log 2 n) ≤ 4/(n:ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (longest_geometric nonneg cost marginal _).trans ?_
  calc
    (n:ℝ)*(1/2:ℝ)^(2*Nat.log 2 n) ≤ (n:ℝ) * (4/(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (one_half_floor_log hn) hn'.le
    _ = 4/(n:ℝ) := by field_simp; ring

private theorem sum_indicators (r m : ℕ) (hr : r ≤ m) (x : ℝ) :
    (∑ k ∈ range m, if k < r then x else 0) = (r:ℝ)*x := by
  induction m with
  | zero =>
    have he : r = 0 := by omega
    simp [he]
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : m < r
    · have h' : r = m+1 := by omega
      subst r
      simp only [if_pos (Nat.lt_succ_self m), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      congr 1
      rw [sum_congr rfl (g := fun _ => x)]
      · simp
      · intro k hk
        have := mem_range.mp hk
        simp [show k < m+1 by omega]
    · rw [if_neg h, add_zero, ih (by omega)]

theorem expectation_eq_sum_above (weight : Ω → ℝ) (cost : Ω → ℕ) (m : ℕ)
    (bound : ∀ w, cost w ≤ m) :
    expectation weight cost = ∑ k ∈ range m, above weight cost k := by
  unfold expectation above
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_indicators _ _ (bound w)]
  exact mul_comm _ _

/-- The expected maximum has an initial segment of at most `K` and a
geometric tail. Independence of the insertion costs is not needed. -/
theorem longest_mean_cutoff {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (normalized : ∑ w, weight w = 1) (cost : Fin n → Ω → ℕ)
    (marginal : ∀ i k, above weight (cost i) k ≤ (1/2:ℝ)^k)
    (m : ℕ) (bound : ∀ i w, cost i w ≤ m) (K : ℕ) :
    expectation weight (longest cost) ≤ (K:ℝ) + 2*(n:ℝ)*(1/2:ℝ)^K := by
  rw [expectation_eq_sum_above weight (longest cost) (K+m)
    (fun w => (longest_le bound w).trans (by omega)), sum_range_add]
  have init : (∑ k ∈ range K, above weight (longest cost) k) ≤ K := by
    simpa using sum_le_sum (s := range K)
      (fun k _ => above_le_one nonneg normalized (longest cost) k)
  have tail : (∑ k ∈ range m, above weight (longest cost) (K+k)) ≤
      (n:ℝ)*(1/2:ℝ)^K * (∑ k ∈ range m, (1/2:ℝ)^k) := by
    rw [mul_sum]
    exact sum_le_sum (fun k _ => by
      simpa only [pow_add, mul_assoc] using longest_geometric nonneg cost marginal (K+k))
  have geo : (∑ k ∈ range m, (1/2:ℝ)^k) ≤ 2 := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero, show (1:ℝ)/(1-1/2) = 2 by norm_num] using
      (geom_sum_Ico_le_of_lt_one (x := (1/2 : ℝ)) (by norm_num) (by norm_num) (m := 0) (n := m))
  have ht := tail.trans (mul_le_mul_of_nonneg_left geo (by positivity))
  linarith

theorem longest_mean_log {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (normalized : ∑ w, weight w = 1) (cost : Fin n → Ω → ℕ) (hn : 0 < n)
    (marginal : ∀ i k, above weight (cost i) k ≤ (1/2:ℝ)^k)
    (m : ℕ) (bound : ∀ i w, cost i w ≤ m) :
    expectation weight (longest cost) ≤ 2*(Nat.clog 2 n : ℝ) + 2/(n:ℝ) := by
  have mid := longest_mean_cutoff nonneg normalized cost marginal m bound (2 * Nat.clog 2 n)
  push_cast at mid
  refine mid.trans (add_le_add_left ?_ _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    2*(n:ℝ)*(1/2:ℝ)^(2*Nat.clog 2 n) ≤ 2*(n:ℝ) * (1/(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (one_half_clog hn) (by positivity)
    _ = 2/(n:ℝ) := by field_simp; ring

/-- Problem 11-1 for any finite model with the usual uniform-probe
marginals. The occupied set may depend on previous insertions. -/
theorem half_full_longest {weight : Ω → ℝ} (nonneg : ∀ w, 0 ≤ weight w)
    (normalized : ∑ w, weight w = 1) (cost : Fin n → Ω → ℕ)
    (hn : 0 < n) (capacity : 2*n ≤ m) (bound : ∀ i w, cost i w ≤ m)
    (uniform : ∀ i k, above weight (cost i) k = occupiedPrefix m i k) :
    above weight (longest cost) (2*Nat.clog 2 n) ≤ 1/(n:ℝ) ∧
    expectation weight (longest cost) ≤ 2*(Nat.clog 2 n : ℝ) + 2/(n:ℝ) := by
  have marg : ∀ i k, above weight (cost i) k ≤ (1/2:ℝ)^k :=
    fun i k => (uniform i k).trans_le (half_full_insertion_tail capacity i k)
  exact ⟨longest_log_tail nonneg cost hn marg, longest_mean_log nonneg normalized cost hn marg m bound⟩

end Ensemble
end CLRS.HashTables.Probes
