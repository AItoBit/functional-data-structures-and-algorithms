import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Problem 8-5. Adjacent moving-average windows -/
namespace CLRS.Linear.Average
open Finset

def window (A : ℕ → ℝ) (i k : ℕ) := ∑ j ∈ range k, A (i+j)

def KSorted {α : Type*} [LE α] (A : ℕ → α) (n k : ℕ) : Prop :=
  ∀ i, i+k < n → A i ≤ A (i+k)

def MovingAverage (A : ℕ → ℝ) (n k : ℕ) :=
  ∀ i, i+k < n → window A i k / k ≤ window A (i+1) k / k

theorem windows_shift (A : ℕ → ℝ) (i k : ℕ) :
    window A (i+1) k + A i = window A i k + A (i+k) := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    simp only [window, sum_range_succ] at *
    rw [show i+1+k = i+(k+1) by omega]
    linarith

theorem average_iff (A : ℕ → ℝ) (n k : ℕ) (hk : 0 < k) :
    MovingAverage A n k ↔ KSorted A n k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  unfold MovingAverage KSorted
  constructor <;> intro H i hi
  · have h := (div_le_div_iff_of_pos_right hp).mp (H i hi)
    linarith [windows_shift A i k]
  · apply (div_le_div_iff_of_pos_right hp).mpr
    linarith [windows_shift A i k,H i hi]

theorem one_sorted_iff {α : Type*} [Preorder α] (A : ℕ → α) (n : ℕ) :
    KSorted A n 1 ↔ ∀ i j, i ≤ j → j < n → A i ≤ A j := by
  constructor
  · intro h i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (h j hj)
  · intro h i hi
    exact h i (i+1) (by omega) hi

def sample (i : ℕ) : ℕ := [2,1,4,3,6,5,8,7,10,9][i]?.getD 0

theorem example_step : KSorted sample 10 2 := by
  intro i hi
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem example_not_sorted : ¬ KSorted sample 10 1 := fun h =>
  (by decide : ¬ sample 0 ≤ sample 1) (h 0 (by decide))

theorem example_permutation :
    ([2,1,4,3,6,5,8,7,10,9] : List ℕ).Perm [1,2,3,4,5,6,7,8,9,10] := by
  exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _
    ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _
    ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _
    ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.swap _ _ _))))))))))))

end CLRS.Linear.Average
