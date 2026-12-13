import DynamicProgramming.MatrixChain
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GeomSum
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Tactic.Linarith

namespace CLRS.DynamicProgramming.MatrixChain

open Finset
open scoped BigOperators

/-- At each positive width w there are n+1-w intervals. Each has w-1 candidate cuts. -/
def slots (n : ℕ) := ∑ d ∈ range n, (n-d)

def cutsChecked (n : ℕ) := ∑ d ∈ range n, (n-d)*d

def references (n : ℕ) := 2 * cutsChecked n

theorem read_row_width (large : Bool) (p : IntervalDP.Penalty) (n i : ℕ) (h : i < n) :
    ((IntervalDP.table large p n n)[i+1]?).map Array.size = some (n-i) := by
  have aux (w : ℕ) (h' : i < w) :
      ((IntervalDP.table large p n w)[i+1]?).map Array.size = some (n-i) := by
    induction w with
    | zero => omega
    | succ w ih =>
      rw [IntervalDP.table, Array.getElem?_push]
      by_cases hw : i = w
      · subst w
        rw [if_pos (IntervalDP.table_size large p n i).symm]
        simp only [IntervalDP.row, Option.map, Array.size_ofFn, Option.some.injEq]
        exact Nat.add_sub_add_right n 1 i
      · rw [if_neg (by rw [IntervalDP.table_size]; omega)]
        exact ih (by omega)
  exact aux n h

theorem slots_step (n : ℕ) : slots (n+1) = slots n + n+1 := by
  unfold slots
  rw [sum_range_succ]
  have e : (∑ d ∈ range n, ((n+1)-d)) = (∑ d ∈ range n, (n-d))+n := by
    calc
      _ = ∑ d ∈ range n, ((n-d)+1) := by
        apply sum_congr rfl
        intro d hd
        have := mem_range.mp hd
        omega
      _ = _ := by simp [sum_add_distrib]
  rw [e]
  omega

theorem slots_exact (n : ℕ) : 2*slots n = n*(n+1) := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots_step]; nlinarith

theorem cuts_step (n : ℕ) :
    cutsChecked (n+1) = cutsChecked n + (∑ d ∈ range n, d) + n := by
  unfold cutsChecked
  rw [sum_range_succ]
  have e : (∑ d ∈ range n, ((n+1)-d)*d) = (∑ d ∈ range n, (n-d)*d) + ∑ d ∈ range n, d := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rw [show (n+1)-d = (n-d)+1 by have := mem_range.mp hd; omega, Nat.add_mul, one_mul]
  rw [e]
  simp

theorem sum_indices_exact (n : ℕ) : 2*(∑ d ∈ range n, d) + n = n*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; nlinarith

theorem reference_identity (n : ℕ) : 3 * references n + n = n^3 := by
  induction n with
  | zero => simp [references,cutsChecked]
  | succ n ih =>
    simp only [references] at ih ⊢
    rw [cuts_step]
    have a := sum_indices_exact n
    nlinarith

theorem reference_count (n : ℕ) : references n = (n^3-n)/3 := by
  have h := reference_identity n
  omega

theorem cubic_checks (n : ℕ) : cutsChecked n ≤ n^3 := by
  have a := reference_identity n
  unfold references at a
  omega

/-- A directed subproblem edge records the shorter interval used at a
particular split of the parent. The two edges per split are distinct. -/
inductive Edge (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → Prop
  | left {i k w : ℕ} : 0 < k → k < w → i+w ≤ n → Edge n (i,w) (i,k)
  | right {i k w : ℕ} : 0 < k → k < w → i+w ≤ n → Edge n (i,w) (i+k,w-k)

theorem edge_decreases {a b : ℕ × ℕ} (h : Edge n a b) : b.2 < a.2 := by
  cases h <;> omega

/-- Number of parenthesizations of d+1 factors under the splitting recurrence. -/
def choices (d : ℕ) := catalan d

theorem choices_recurrence (n : ℕ) :
    choices (n+1) = ∑ i : Fin (n+1), choices i * choices (n-i) :=
  catalan_succ n

theorem choices_exp (n : ℕ) (h : 0 < n) : 2^(n-1) ≤ choices n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [choices]
    | succ n ih =>
      have prev := ih (Nat.zero_lt_succ n)
      rw [choices_recurrence, Fin.sum_univ_succ]
      have hsum : choices (n+1) * choices 0 ≤
          ∑ i : Fin (n+1), choices i.succ * choices (n+1-i.succ) := by
        have h := single_le_sum (f := fun i : Fin (n+1) =>
          choices i.succ * choices (n+1-i.succ)) (fun _ _ => Nat.zero_le _)
          (mem_univ (Fin.last n))
        simpa using h
      simp only [Fin.val_zero, Nat.sub_zero, choices, catalan_zero, Nat.mul_one, Nat.one_mul,
        Nat.succ_sub_one] at hsum prev ⊢
      rw [pow_succ]
      omega

/-- The naive recursive algorithm calls both children at every split.
For d+1 factors the exact number of calls is 3^d. -/
def CallLaw (T : ℕ → ℕ) :=
  T 0 = 1 ∧ ∀ d, T (d+1) = 1 + 2 * (∑ k ∈ range (d+1), T k)

theorem calls_closed_law : CallLaw (fun d => 3^d) := by
  refine ⟨rfl, ?_⟩
  intro d
  have h := geom_sum_mul_add (2 : ℕ) (d+1)
  simpa only [show (2:ℕ)+1=3 by decide, Nat.mul_comm, Nat.add_comm] using h.symm

theorem calls_exact (T : ℕ → ℕ) (h : CallLaw T) (d : ℕ) :
    T d = 3^d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => exact h.1
    | succ d =>
      calc
        T (d+1) = 1 + 2 * (∑ k ∈ range (d+1), T k) := h.2 d
        _ = 1 + 2 * (∑ k ∈ range (d+1), 3^k) := by
          rw [sum_congr rfl (fun k hk => ih k (mem_range.mp hk))]
        _ = _ := (calls_closed_law.2 d).symm

theorem recursive_work_lower (T : ℕ → ℕ) (h0 : 1 ≤ T 0)
    (hstep : ∀ d, 2 * (∑ k ∈ range (d+1), T k) + (d+2) ≤ T (d+1))
    (d : ℕ) : 2^d ≤ T d := by
  induction d with
  | zero => exact h0
  | succ d ih =>
    have step := hstep d
    have last : T d ≤ ∑ k ∈ range (d+1), T k :=
      single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [pow_succ]
    omega

/-- Catalan ratios are eventually at least 7/2, whereas the naive recursion
grows by a factor of three per extra matrix in the call-count model. -/
theorem enumeration_factor (n : ℕ) (hn : 10 ≤ n) :
    7 * choices n ≤ 2 * choices (n+1) := by
  have e := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom n, ← succ_mul_catalan_eq_centralBinom (n+1)] at e
  have eq : (n+2)*choices (n+1) = 2*(2*n+1)*choices n := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1)
    simpa [choices, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e
  apply Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n+2)
  calc
    (n+2)*(7*choices n) = (7*(n+2))*choices n := by ring
    _ ≤ (2*(2*(2*n+1)))*choices n := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((n+2)*choices (n+1)) := by rw [eq]; ring
    _ = _ := by ring

end CLRS.DynamicProgramming.MatrixChain
