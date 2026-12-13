import Prob.HiringLaw
import Mathlib.Analysis.Asymptotics.Defs

/-! # Exact and asymptotic costs of both hiring procedures -/
namespace CLRS.Prob.Hiring
open Filter Real Asymptotics Finset
noncomputable section

/-- Probability of exactly k hires in a uniform ordering of n candidates. -/
def probability (n k : ℕ) : ℝ :=
  average fun σ : Ranks n => if hires σ = k then 1 else 0

theorem probability_succ (n k : ℕ) :
    probability (n+1) (k+1) =
      (probability n k + n * probability n (k+1)) / ((n:ℝ)+1) := by
  unfold probability
  apply average_step
  intro σ x
  by_cases h : x = Fin.last n <;> simp [hires_insert, h]

theorem probability_zero (n : ℕ) : probability (n+1) 0 = 0 := by
  have pos (σ : Ranks (n+1)) : hires σ ≠ 0 :=
    (Nat.one_le_iff_ne_zero.mp (hire_bounds _ (Nat.succ_pos n)).1)
  simp only [probability, pos, ↓reduceIte, average_const]

theorem probability_too_many (n k : ℕ) (h : n < k) : probability n k = 0 := by
  have neq (σ : Ranks n) : hires σ ≠ k := by
    by_cases hn : 0 < n
    · exact ((hire_bounds (rank σ) hn).2.trans_lt h).ne
    · obtain rfl : n = 0 := by omega
      exact Nat.ne_of_lt h
  simp only [probability, neq, ↓reduceIte, average_const]

/-- Exercise 5.2-1. The event that every candidate is hired has probability 1/n!. -/
theorem probability_all (n : ℕ) : probability n n = 1 / (n.factorial:ℝ) := by
  induction n with
  | zero =>
    have eq (σ : Ranks 0) : hires σ = 0 := rfl
    simp [probability, eq, average_const]
  | succ n ih =>
    rw [probability_succ, ih, probability_too_many _ _ (by omega), Nat.factorial_succ]
    push_cast
    rw [← div_div]
    ring

/-- Exercise 5.2-1. Exactly one hire among n+1 candidates. -/
theorem probability_one (n : ℕ) : probability (n+1) 1 = 1 / ((n:ℝ)+1) := by
  induction n with
  | zero => simpa using probability_all 1
  | succ n ih =>
    rw [probability_succ _ 0, probability_zero, ih, Nat.cast_add, Nat.cast_one]
    field_simp

/-- Exercise 5.2-2. Exactly two hires among n+1 candidates. -/
theorem probability_two (n : ℕ) : probability (n+1) 2 = H n / ((n:ℝ)+1) := by
  induction n with
  | zero => simp [probability_too_many]
  | succ n ih =>
    rw [probability_succ _ 1, probability_one n, ih, H_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Randomly permute the supplied list, then run the same hiring loop. -/
def randomized {n : ℕ} (input draw : Ranks n) : ℕ :=
  (run n (fun i => (input (draw i)).val)).2

/-- Composition by any fixed ordering preserves the whole distribution,
including probabilities of atypical costs. -/
theorem input_independent {n : ℕ} (input : Ranks n) (f : ℕ → ℝ) :
    average (fun draw => f (randomized input draw)) =
      average (fun σ : Ranks n => f (hires σ)) := by
  unfold average
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft input) (fun σ : Ranks n => f (hires σ))

theorem randomized_distribution {n : ℕ} (input : Ranks n) (k : ℕ) :
    average (fun draw => if randomized input draw = k then 1 else 0) = probability n k :=
  input_independent input (fun m => if m = k then 1 else 0)

def averageCost (ch : ℝ) (n : ℕ) : ℝ :=
  average (fun σ : Ranks n => ch * hires σ)
def expectedCost {n : ℕ} (ch : ℝ) (input : Ranks n) : ℝ :=
  average (fun draw => ch * randomized input draw)

theorem averageCost_eq (ch : ℝ) (n : ℕ) : averageCost ch n = ch * H n := by
  rw [← expected_hires]
  unfold averageCost average
  rw [← mul_sum, mul_div_assoc]

theorem expectedCost_eq {n : ℕ} (ch : ℝ) (input : Ranks n) : expectedCost ch input = ch * H n :=
  (input_independent input (fun m => ch * m)).trans (averageCost_eq ch n)

theorem total_average (ci ch : ℝ) (n : ℕ) :
    average (cost ci ch : Ranks n → ℝ) = ci * n + ch * H n := by
  rw [← averageCost_eq, ← average_const (n:=n) (ci*n)]
  unfold averageCost average cost
  rw [sum_add_distrib, add_div]

private theorem harmonic_diff {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1 / x := by
  have hy : 0 < x+1 := by positivity
  have a := log_le_sub_one_of_pos (div_pos hx hy)
  have b := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at a
  rw [log_div hy.ne' hx.ne', add_div, div_self hx.ne'] at b
  rw [show x / (x+1) = 1 - 1 / (x+1) by field_simp] at a
  constructor <;> linarith

/-- Equation (5.5) with explicit finite bounds. -/
theorem harmonic_bounds (n : ℕ) : log ((n:ℝ)+1) ≤ H n ∧ H n ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [H_succ]
    push_cast
    constructor
    · linarith [(harmonic_diff (x:=(n:ℝ)+1) (by positivity)).2, ih.1]
    · by_cases hn : n = 0
      · simp [hn]
      linarith [(harmonic_diff (x:=(n:ℝ)) (by positivity)).1, ih.2]

/-- Lemma 5.2. The probability space is the input order. -/
theorem lemma52 (ch : ℝ) :
    averageCost ch =O[atTop] (fun n : ℕ => ch * log n) := by
  apply IsBigO.of_bound 2
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop 1] with n hn
  have h := harmonic_bounds n
  have hl := log_nonneg (show (1:ℝ) ≤ n+1 by simp)
  rw [averageCost_eq, norm_mul, norm_mul, norm_of_nonneg (hl.trans h.1),
    norm_of_nonneg (zero_le_one.trans hn), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [h.2]) (norm_nonneg _)

/-- Lemma 5.3. The same bound holds for every sequence of fixed inputs. -/
theorem lemma53 (ch : ℝ) (input : ∀ n : ℕ, Ranks n) :
    (fun n => expectedCost ch (input n)) =O[atTop] (fun n : ℕ => ch * log n) := by
  have eq : (fun n => expectedCost ch (input n)) = averageCost ch := by
    funext n
    rw [expectedCost_eq, averageCost_eq]
  rw [eq]
  exact lemma52 ch

end
end CLRS.Prob.Hiring
