import Quick.RatesCore
import Mathlib.Tactic.IntervalCases

/-! # Nearly sorted inputs can favor insertion sort -/
namespace CLRS.Quick.Rates
open Core Hybrid

/-- Only the first two keys are reversed. -/
def nearly (m : ℕ) : List ℕ := 1 :: 0 :: List.range' 2 m

private theorem inv_eq_zero {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    inversions xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨le, hp⟩ := List.pairwise_cons.mp h
    have H : xs.filter (fun y => decide (y<x)) = [] := by
      exact List.filter_eq_nil_iff.mpr (by intro y hy; simp [not_lt_of_ge (le y hy)])
    simp [inversions,small,H,ih hp]

theorem nearly_inversions (m : ℕ) : inversions (nearly m) = 1 := by
  let xs := List.range' 2 m
  have H (y : ℕ) (hy : y ∈ xs) : 2 ≤ y := by
    obtain ⟨i,_,e⟩ := List.mem_range'.mp hy
    omega
  have F : xs.filter (fun y => decide (y<1)) = [] :=
    List.filter_eq_nil_iff.mpr (by intro y hy; simp [show ¬y<1 by have := H y hy; omega])
  have e := inv_eq_zero (xs:=xs) ((List.pairwise_lt_range' (s:=2) (n:=m) 1).imp
    (by intro i j h; exact h.le))
  have N : ∀ a ∈ xs, a ≠ 0 := by intro a ha; have := H a ha; omega
  change inversions (1 :: 0 :: xs) = 1
  simp [inversions,small,F,e,N]
  exact N

private theorem nearly_at {m i : ℕ} (hi : 1 ≤ i) (hn : i ≤ m+2) :
    array (nearly m) i = if i=1 then 1 else if i=2 then 0 else i-1 := by
  unfold array nearly
  by_cases a : i = 1
  · subst i; rfl
  · by_cases b : i = 2
    · subst i; rfl
    · have h : i-1 = (i-3)+1+1 := by omega
      rw [h,if_neg a,if_neg b, List.getElem?_cons_succ,List.getElem?_cons_succ,
        List.getElem?_range' (show i-3<m by omega)]
      simp
      omega

private theorem large_pivots (m : ℕ) {r : ℕ} (hr : r ≤ m+2) (h : 3 ≤ r) :
    ∀ i, 1 ≤ i → i ≤ r → array (nearly m) i ≤ array (nearly m) r := by
  intro i hi hir
  rw [nearly_at hi (hir.trans hr),nearly_at (by omega) hr,
    if_neg (by omega : r ≠ 1), if_neg (by omega : r ≠ 2)]
  split <;> try omega
  split <;> omega

private theorem nearly_quick_cost (m r : ℕ) (hr : r ≤ m+2) :
    2*(quicksort 1 r (array (nearly m))).2.2 = r*(r-1) := by
  let A := array (nearly m)
  change 2*(quick lastPivot 1 r A).2.2 = r*(r-1)
  by_cases H : 3 ≤ r
  · rw [last_step 1 r A ⟨by omega,by omega⟩,
      partition_max_last _ _ _ (by omega) (large_pivots m hr H)]
    have ih := nearly_quick_cost m (r-1) (by omega)
    change 2*(quick lastPivot 1 (r-1) A).2.2 = (r-1)*(r-1-1) at ih
    have e (B : Arr ℕ) : quick lastPivot (r+1) r B = (B,0,0) := by rw [quick,dif_neg (by omega)]
    simp only [e,add_zero]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    simp only [Nat.succ_sub_one] at ih ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp only [Nat.succ_sub_one] at ih
    change 2*(k+1+(quick lastPivot 1 (k+1) A).2.2) = (k+1+1)*(k+1)
    nlinarith
  · interval_cases r
    · rw [quick,dif_neg (by decide)]; rfl
    · rw [quick,dif_neg (by decide)]; rfl
    · rw [last_step 1 2 A (by decide)]
      obtain ⟨part,_,_⟩ := partition_spec 1 2 A (by decide)
      let z := partition 1 2 A
      change Parted 1 z.1 2 z.2 at part
      have j : z.1=1 ∨ z.1=2 := by have := part.1; have := part.2.1; omega
      change 2*(2-1+(quick lastPivot 1 (z.1-1) z.2).2.2 +
        (quick lastPivot (z.1+1) 2 (quick lastPivot 1 (z.1-1) z.2).1).2.2) = 2*(2-1)
      rcases j with h|h <;> simp only [h] <;> rw [quick,dif_neg (by decide),quick,dif_neg (by decide)] <;> rfl
termination_by r
decreasing_by omega

/-- Exercise 7.2-4. The same family has one inversion and yields
quadratic comparisons under the chapter's last-pivot procedure. -/
theorem insertion_advantage (m : ℕ) :
    (insertSort (nearly m)).2 ≤ (m+2)+1 ∧
    2*(quicksort 1 (m+2) (array (nearly m))).2.2 = (m+2)*(m+1) := by
  have h := (insertion (nearly m)).2.2
  rw [nearly_inversions] at h
  have hl : (nearly m).length = m+2 := by simp [nearly,Nat.add_assoc]
  rw [hl] at h
  exact ⟨h,by simpa only [show m+2-1 = m+1 by omega] using nearly_quick_cost m (m+2) le_rfl⟩

end CLRS.Quick.Rates
