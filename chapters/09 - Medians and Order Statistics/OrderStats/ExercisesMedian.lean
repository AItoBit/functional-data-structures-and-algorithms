import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Binary partition for the median of two sorted arrays (9.3-8)

A cut takes i entries from the first array and n-i from the second. Find
the largest i whose last left entry from the first array fits before
the first right entry from the second. -/
namespace CLRS.OrderStats.Exercises

def binary (P : ℕ → Bool) (l d : ℕ) : ℕ × ℕ :=
  if h : d = 0 then (l, 0)
  else
    let m := (d+1)/2
    let z := if P (l+m) then binary P (l+m) (d-m) else binary P l (m-1)
    (z.1,z.2+1)
termination_by d
decreasing_by all_goals omega

theorem binary_spec (P : ℕ → Bool) (l d : ℕ) (hl : P l = true)
    (hr : P (l+d+1) = false) :
    l ≤ (binary P l d).1 ∧ (binary P l d).1 ≤ l+d ∧
      P (binary P l d).1 = true ∧ P ((binary P l d).1+1) = false := by
  rw [binary]
  split
  · subst d
    simp [hl]; simpa using hr
  · rename_i h
    let m := (d+1)/2
    by_cases b : P (l+m) = true
    · have r := binary_spec P (l+m) (d-m) b (by
        rw [show (l+m)+(d-m)+1=l+d+1 by unfold m; omega]; exact hr)
      simp only [show P (l+(d+1)/2) = true from b, if_true]
      have h₁ := r.1
      change l ≤ (binary P (l+m) (d-m)).1 ∧ (binary P (l+m) (d-m)).1 ≤ l+d ∧ _
      have h₂ := r.2.1
      exact ⟨by omega,by omega,r.2.2⟩
    · have f : P (l+m) = false := Bool.eq_false_iff.mpr b
      have r := binary_spec P l (m-1) hl (by
        rw [show l+(m-1)+1=l+m by unfold m; omega]; exact f)
      simp only [show ¬ P (l+(d+1)/2) = true from b, if_false]
      exact ⟨r.1,r.2.1.trans (by unfold m; omega),r.2.2⟩
termination_by d
decreasing_by all_goals omega

theorem binary_cost (P : ℕ → Bool) (l d : ℕ) :
    (binary P l d).2 ≤ Nat.clog 2 (d+1) := by
  rw [binary]
  split
  · simp
  · rename_i h
    rw [Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ d+1)]
    let m := (d+1)/2
    by_cases b : P (l+m) = true
    · simp only [show P (l+(d+1)/2) = true from b,if_true]
      apply Nat.add_le_add_right
      exact (binary_cost P (l+m) (d-m)).trans (Nat.clog_mono_right _ (by unfold m; omega))
    · simp only [show ¬ P (l+(d+1)/2) = true from b,if_false]
      apply Nat.add_le_add_right
      exact (binary_cost P l (m-1)).trans (Nat.clog_mono_right _ (by unfold m; omega))
termination_by d
decreasing_by all_goals omega

variable {α : Type*} [LinearOrder α]

/-- Boolean feasible left cut. The upper endpoint n+1 is an artificial
failure used by the search. No array read is needed there. -/
def feasible (A B : ℕ → α) (n i : ℕ) : Bool :=
  if i = 0 then true else if i ≤ n then decide (A (i-1) ≤ B (n-i)) else false

def cut (A B : ℕ → α) (n : ℕ) := binary (feasible A B n) 0 n

theorem cut_spec (A B : ℕ → α) (n : ℕ) :
    let i := (cut A B n).1
    i ≤ n ∧ (0 < i → A (i-1) ≤ B (n-i)) ∧ (i < n → B (n-i-1) ≤ A i) := by
  let i := (cut A B n).1
  have H := binary_spec (feasible A B n) 0 n (by simp [feasible]) (by simp [feasible])
  change 0 ≤ i ∧ i ≤ 0+n ∧ feasible A B n i = true ∧ feasible A B n (i+1) = false at H
  have hin : i ≤ n := by omega
  refine ⟨hin, ?_, ?_⟩
  · intro h
    change A (i-1) ≤ B (n-i)
    have E := H.2.2.1
    rwa [feasible,if_neg (Nat.ne_of_gt h),if_pos hin,decide_eq_true_eq] at E
  · intro h
    have H' := H.2.2.2
    rw [feasible,if_neg (by omega : i+1 ≠ 0),if_pos (by omega : i+1 ≤ n),
      decide_eq_false_iff_not] at H'
    have a : i+1-1 = i := by omega
    have b : n-(i+1) = n-i-1 := by omega
    rw [a,b] at H'
    exact (le_of_not_ge H')

def medianAt (A B : ℕ → α) (n i : ℕ) : α :=
  if i = 0 then B (n-1)
  else if n ≤ i then A (i-1)
  else max (A (i-1)) (B (n-i-1))

def lowerMedian (A B : ℕ → α) (n : ℕ) : α × ℕ :=
  let z := cut A B n
  (medianAt A B n z.1,z.2+1)

def SortedOn (A : ℕ → α) (n : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < n → A i ≤ A j

/-- All n entries in the selected prefixes are at most the median, and
all n entries after the cut are at least it. At least one of the selected
prefixes ends in the median itself. -/
theorem medianAt_spec (A B : ℕ → α) {n i : ℕ} (hn : 0 < n)
    (ha : SortedOn A n) (hb : SortedOn B n) (hi : i ≤ n)
    (hAB : 0 < i → A (i-1) ≤ B (n-i))
    (hBA : i < n → B (n-i-1) ≤ A i) :
    let m := medianAt A B n i
    (∀ j < i, A j ≤ m) ∧ (∀ j < n-i, B j ≤ m) ∧
    (∀ j, i ≤ j → j < n → m ≤ A j) ∧
    (∀ j, n-i ≤ j → j < n → m ≤ B j) ∧
    ((0 < i ∧ m = A (i-1)) ∨ (i < n ∧ m = B (n-i-1))) := by
  by_cases iz : i = 0
  · subst i
    rw [medianAt, if_pos rfl]
    refine ⟨fun j h => by omega,fun j h => hb _ _ (by omega) (by omega),?_,?_,?_⟩
    · intro j _ hj
      exact (hBA hn).trans (ha _ _ (by omega) hj)
    · omega
    · exact Or.inr ⟨hn,rfl⟩
  by_cases izn : i = n
  · subst i
    rw [medianAt,if_neg hn.ne',if_pos le_rfl]
    refine ⟨fun j h => ha _ _ (by omega) (by omega),fun j h => by omega,?_,?_,Or.inl ⟨hn,rfl⟩⟩
    · omega
    · intro j _ hj
      exact (hAB hn).trans (hb _ _ (by omega) hj)
  · have ip : 0 < i := by omega
    have it : i < n := by omega
    rw [medianAt,if_neg iz,if_neg (by omega : ¬ n ≤ i)]
    refine ⟨fun j h => (ha _ _ (by omega) (by omega)).trans (le_max_left _ _),
      fun j h => (hb _ _ (by omega) (by omega)).trans (le_max_right _ _),?_,?_,?_⟩
    · intro j h hn'
      exact max_le (ha _ _ (by omega) hn') ((hBA it).trans (ha _ _ h hn'))
    · intro j h hn'
      exact max_le ((hAB ip).trans (hb _ _ h hn')) (hb _ _ (by omega) hn')
    · rcases le_total (A (i-1)) (B (n-i-1)) with t|t
      · exact Or.inr ⟨it,max_eq_right t⟩
      · exact Or.inl ⟨ip,max_eq_left t⟩

theorem median_comparisons (A B : ℕ → α) (n : ℕ) :
    (lowerMedian A B n).2 ≤ Nat.clog 2 (n+1)+1 :=
  Nat.add_le_add_right (binary_cost (feasible A B n) 0 n) _

end CLRS.OrderStats.Exercises
