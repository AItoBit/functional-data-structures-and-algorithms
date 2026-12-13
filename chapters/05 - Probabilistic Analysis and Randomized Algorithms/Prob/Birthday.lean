import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # §5.4.1. Uniform birthday strings

The sample space is all functions from k labelled positions to n days.
Injection is exactly the event that the string is a k-permutation. -/

namespace CLRS.Prob.Birthday
open Finset Real
noncomputable section
variable {n k : ℕ}

abbrev Word (n k : ℕ) := Fin k → Fin n

theorem words (n k : ℕ) : Fintype.card (Word n k) = n^k := by
  simp [Word, Fintype.card_fun]

/-- Sum over the first letter and the remaining word independently. -/
theorem first_letter (F : Word n (k+1) → ℕ) :
    ∑ w, F w = ∑ d : Fin n, ∑ w : Word n k, F (Fin.cons d w) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  rfl

/-- Exercise 5.4-5. Count the words with no repeated letter. -/
theorem injection_count (n k : ℕ) :
    Fintype.card {w : Word n k // Function.Injective w} = n.descFactorial k := by
  let e : {w : Word n k // Function.Injective w} ≃ (Fin k ↪ Fin n) :=
    ⟨fun w => ⟨w.val, w.property⟩, fun w => ⟨w.toFun, w.inj'⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

def distinct (n k : ℕ) : ℝ :=
  (Fintype.card {w : Word n k // Function.Injective w} : ℝ) / Fintype.card (Word n k)

theorem distinct_eq (n k : ℕ) : distinct n k = (n.descFactorial k : ℝ) / (n:ℝ)^k := by
  rw [distinct, injection_count, words, Nat.cast_pow]

theorem distinct_zero (n : ℕ) : distinct n 0 = 1 := by simp [distinct_eq]

theorem distinct_nonneg (n k : ℕ) : 0 ≤ distinct n k := by rw [distinct_eq]; positivity

theorem impossible (h : n < k) : distinct n k = 0 := by
  rw [distinct_eq, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, zero_div]

/-- Equation (5.7), including the case when every day is occupied. -/
theorem distinct_step (n k : ℕ) :
    distinct n (k+1) = distinct n k * (↑(n-k) / (n:ℝ)) := by
  simp only [distinct_eq, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  rw [div_mul_div_comm, mul_comm (↑(n-k) : ℝ)]

theorem distinct_antitone (hn : 0 < n) : Antitone (distinct n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [distinct_step]
  exact mul_le_of_le_one_right (distinct_nonneg _ _) ((div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.sub_le n k))

theorem distinct_product (hn : 0 < n) (hk : k ≤ n) :
    distinct n k = ∏ i ∈ range k, (1 - (i:ℝ)/n) := by
  induction k with
  | zero => simp [distinct_zero]
  | succ k ih =>
    rw [distinct_step, ih (by omega), prod_range_succ, Nat.cast_sub (by omega : k ≤ n),
      sub_div, div_self (by positivity : (n:ℝ) ≠ 0)]

/-- Bound the entire product, including sizes past the pigeonhole threshold. -/
theorem distinct_exp (hn : 0 < n) (k : ℕ) :
    distinct n k ≤ exp (-((k:ℝ) * (k-1)) / (2*n)) := by
  induction k with
  | zero => simp [distinct_zero]
  | succ k ih =>
    by_cases h : k ≤ n
    · have hp : (0:ℝ) < n := by positivity
      have hh : (↑(n-k) : ℝ)/n ≤ exp (-(k:ℝ)/n) := by
        rw [Nat.cast_sub h, sub_div, div_self hp.ne', neg_div, sub_eq_add_neg, add_comm]
        exact add_one_le_exp _
      rw [distinct_step]
      refine (mul_le_mul ih hh (by positivity) (exp_pos _).le).trans ?_
      rw [← exp_add, Nat.cast_add, Nat.cast_one]
      apply le_of_eq
      congr 1
      field_simp
      ring
    · rw [impossible (by omega : n < k+1)]
      exact (exp_pos _).le

theorem half_sufficient (hn : 0 < n) (h : 2 * n * log 2 ≤ (k:ℝ) * (k-1)) :
    1/2 ≤ 1 - distinct n k := by
  have he : -((k:ℝ) * (k-1)) / (2*n) ≤ -log 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*n)]
    linarith
  have h' := (distinct_exp hn k).trans (exp_le_exp.mpr he)
  rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2)] at h'
  linarith

theorem sqrt_sufficient (hn : 0 < n)
    (h : (1 + √(1 + 8 * n * log 2)) / 2 ≤ (k:ℝ)) :
    1/2 ≤ 1 - distinct n k := by
  have hg := log_pos (by norm_num : (1:ℝ) < 2)
  have he : √(1 + 8*n*log 2) ≤ 2*(k:ℝ)-1 := by linarith
  apply half_sufficient hn
  nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 1 + 8*n*log 2),
    pow_le_pow_left₀ (sqrt_nonneg _) he 2]

/-- A monotone crossing test with two exact neighboring counts. -/
theorem crossing {p : ℕ → ℝ} (hp : Antitone p) {m : ℕ}
    (lo : 1/2 < p m) (hi : p (m+1) < 1/2) (k : ℕ) :
    (1/2 ≤ 1 - p k ↔ m+1 ≤ k) ∧ (1/2 < 1 - p k ↔ m+1 ≤ k) := by
  by_cases hk : m+1 ≤ k
  · have := hp hk
    exact ⟨iff_of_true (by linarith) hk, iff_of_true (by linarith) hk⟩
  · have := hp (show k ≤ m by omega)
    exact ⟨iff_of_false (by linarith) hk, iff_of_false (by linarith) hk⟩

theorem half_check {a b d m n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (hp : Antitone p)
    (h₁ : p m = (a:ℝ) / (n:ℝ)^m) (h₂ : p (m+1) = (b:ℝ) / (n:ℝ)^(m+1))
    (h : n^m < 2*a ∧ 2*b < n^(m+1)) :
    (1/2 ≤ 1 - p d ↔ m+1 ≤ d) ∧ (1/2 < 1 - p d ↔ m+1 ≤ d) := by
  apply crossing hp (m:=m)
  · rw [h₁, div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
    exact_mod_cast h.1
  · rw [h₂, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast h.2

theorem earth (k : ℕ) : 1/2 ≤ 1 - distinct 365 k ↔ 23 ≤ k :=
  (half_check (n:=365) (m:=22) (by decide) _ (distinct_antitone (by decide : 0 < 365))
    (distinct_eq _ _) (distinct_eq _ _) (by decide +kernel)).1

theorem mars (k : ℕ) : 1/2 ≤ 1 - distinct 669 k ↔ 31 ≤ k :=
  (half_check (n:=669) (m:=30) (by decide) _ (distinct_antitone (by decide : 0 < 669))
    (distinct_eq _ _) (distinct_eq _ _) (by decide +kernel)).1

end
end CLRS.Prob.Birthday
