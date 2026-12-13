import Heap.Build
import Heap.Levels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Sift-down and construction costs

A charge counts one visit, whether or not a swap occurs. Each visit uses
at most two key comparisons and one swap. -/
namespace CLRS.Heap.Build
open Finset
variable {α : Type*} [LinearOrder α]

theorem sift_bound {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (A : ℕ → α) :
    2 ^ (sift n i A).2 * i ≤ n := by
  rw [sift]
  split
  · rename_i h
    obtain ⟨hc,le⟩ : Child i (winner n A i) ∧ winner n A i ≤ n := by
      rcases winner_side n A i with e|e
      · omega
      exact e
    have hg : 2*i ≤ winner n A i := by unfold Child at hc; omega
    have hb := sift_bound (i := winner n A i) (by omega) le (swap A i (winner n A i))
    change 2 ^ ((sift n (winner n A i) (swap A i (winner n A i))).2 + 1) * i ≤ n
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hg).trans hb
  · simpa using hn
termination_by n+1-i
decreasing_by omega

theorem swaps_height {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) (A : ℕ → α) :
    (sift n i A).2 ≤ Nat.log 2 (n/i) := by
  apply (Nat.pow_le_iff_le_log (by decide : 1 < 2) (Nat.div_pos hn hi).ne').mp
  exact (Nat.le_div_iff_mul_le hi).mpr (sift_bound hi hn A)

/-- A counted implementation of the bottom-up loop. -/
def counted (n : ℕ) : ℕ → (ℕ → α) → (ℕ → α) × ℕ
  | 0, A => (A,0)
  | j+1, A =>
    let r := sift n (j+1) A
    let s := counted n j r.1
    (s.1, s.2+r.2+1)

theorem counted_value (n j : ℕ) (A : ℕ → α) : (counted n j A).1 = buildLoop n j A := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih => exact ih _

theorem counted_bounds {n j : ℕ} (A : ℕ → α) (h : j ≤ n) :
    j ≤ (counted n j A).2 ∧
    (counted n j A).2 ≤ j + ∑ k ∈ range j, Nat.log 2 (n/(k+1)) := by
  induction j generalizing A with
  | zero => simp [counted]
  | succ j ih =>
    have h₁ := ih (heapify n (j+1) A) (by omega)
    have h₂ := swaps_height (Nat.succ_pos j) h A
    rw [sum_range_succ, counted]
    change j+1 ≤ (counted n j (heapify n (j+1) A)).2+(sift n (j+1) A).2+1 ∧ _
    simp only [heapify, Nat.succ_eq_add_one] at h₁ h₂
    simp only [heapify, Nat.succ_eq_add_one]
    -- Arithmetic uses the normalized child index.
    omega

private theorem count_height_le (n j h : ℕ) :
    ((range j).filter (fun k => h < Nat.log 2 (n/(k+1)))).card ≤ n / 2^(h+1) := by
  apply (Finset.card_le_card ?_).trans_eq (Finset.card_range _)
  intro k hk
  obtain ⟨_,hk⟩ := Finset.mem_filter.mp hk
  have hn : n/(k+1) ≠ 0 := by
    intro e
    simp [e] at hk
  have hd := (Nat.pow_le_iff_le_log (by decide : 1 < 2) hn).mpr (show h+1 ≤ Nat.log 2 (n/(k+1)) by omega)
  have he := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hd
  rw [Nat.mul_comm] at he
  exact Finset.mem_range.mpr ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr he)

theorem height_sum (n j : ℕ) :
    (∑ k ∈ range j, Nat.log 2 (n/(k+1))) ≤ n := by
  let d := Nat.log 2 n
  have e (k : ℕ) : Nat.log 2 (n/(k+1)) ≤ d :=
    Nat.log_mono_right (Nat.div_le_self _ _)
  calc
    _ = ∑ k ∈ range j, ∑ h ∈ range d, if h < Nat.log 2 (n/(k+1)) then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [show (range d).filter (fun h => h < Nat.log 2 (n/(k+1))) =
        range (Nat.log 2 (n/(k+1))) by ext h; simp; have := e k; omega, card_range]
      rfl
    _ = ∑ h ∈ range d, ((range j).filter (fun k => h < Nat.log 2 (n/(k+1)))).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [← sum_filter]
      simp
    _ ≤ _ := (sum_le_sum fun h _ => count_height_le n j h).trans (Geometry.geometric_budget n d)

theorem build_linear (n : ℕ) (A : ℕ → α) :
    n/2 ≤ (counted n (n/2) A).2 ∧ (counted n (n/2) A).2 ≤ n/2+n := by
  obtain ⟨hl,hu⟩ := counted_bounds A (Nat.div_le_self n 2)
  exact ⟨hl,hu.trans (Nat.add_le_add_left (height_sum n (n/2)) _)⟩

end CLRS.Heap.Build
