import OrderStats.AltPairs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-! The three contributions in Problem 9-4(b) and the linear bound. -/
namespace CLRS.OrderStats.Alt
open Finset CLRS.Quick.Expect
noncomputable section

def weight (k i j : ℕ) : ℝ := if i < j then 1 / ((max k j-min k i+1 : ℕ):ℝ) else 0
def total (n k : ℕ) : ℝ := 2 * ∑ i ∈ range n, ∑ j ∈ range n, weight k i j

def crossing (n k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ∑ j ∈ Ico k n, 1 / ((j-i+1:ℕ):ℝ)

def rightSide (n k : ℕ) : ℝ := ∑ j ∈ Ico (k+1) n, (j-k-1:ℕ) / ((j-k+1:ℕ):ℝ)
def leftSide (k : ℕ) : ℝ := ∑ i ∈ range k, (k-i-1:ℕ) / ((k-i+1:ℕ):ℝ)

def totalX {n : ℕ} (k : Fin n) (p : Order n) : ℝ := ∑ i, ∑ j, X k i j p

theorem total_expectation {n : ℕ} (k : Fin n) :
    mean (totalX k) = total n k.val := by
  unfold totalX total
  simp_rw [mean_sum,mul_sum]
  have e (i j : Fin n) : mean (X k i j) = 2 * weight k.val i.val j.val := by
    by_cases h : i < j
    · rw [mean_indicator k i j h,weight,if_pos (show i.val < j.val from h),div_eq_mul_inv]
      simp [spanLength, one_div]
    · simp [mean,X,h,weight,show ¬i.val < j.val from h]
  simp_rw [e, ← mul_sum]
  congr 1
  change (∑ i : Fin n, ∑ j : Fin n, weight k.val i.val j.val) = _
  simp_rw [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, weight k.val i j) n

theorem term_split (k i j : ℕ) :
    weight k i j =
      (if i ≤ k ∧ k ≤ j ∧ i < j then 1 / ((j-i+1:ℕ):ℝ) else 0) +
      (if k < i ∧ i < j then 1 / ((j-k+1:ℕ):ℝ) else 0) +
      (if i < j ∧ j < k then 1 / ((k-i+1:ℕ):ℝ) else 0) := by
  by_cases a : i < j
  · have H : i ≤ k ∧ k ≤ j ∨ k < i ∨ j < k := by omega
    rcases H with ⟨b,c⟩|b|b
    · simp [weight,a,b,c,max_eq_right c,min_eq_right b,not_lt.mpr b,not_lt.mpr c]
    · have h : k ≤ j := by omega
      simp [weight,a,b,h,max_eq_right h,min_eq_left b.le,not_le.mpr b,not_lt.mpr h]
    · have h : i ≤ k := by omega
      simp [weight,a,b,h,max_eq_left b.le,min_eq_right h,not_le.mpr b,not_lt.mpr h]
  · simp [weight,a]

theorem crossing_exact {n k : ℕ} (hk : k < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i ≤ k ∧ k ≤ j ∧ i < j
      then 1 / ((j-i+1:ℕ):ℝ) else 0) = crossing n k - 1 := by
  have E (i j : ℕ) :
      (if i ≤ k ∧ k ≤ j ∧ i < j then 1 / ((j-i+1:ℕ):ℝ) else 0) =
      (if i ≤ k ∧ k ≤ j then 1 / ((j-i+1:ℕ):ℝ) else 0) -
        (if i = k ∧ j = k then 1 else 0) := by
    by_cases h : i ≤ k ∧ k ≤ j
    · by_cases h' : i < j
      · have ne : ¬ (i = k ∧ j = k) := by omega
        simp [h,h',ne]
      · have e : i = k ∧ j = k := by omega
        obtain ⟨rfl,rfl⟩ := e
        simp
    · have H : ¬ (i ≤ k ∧ k ≤ j ∧ i < j) := by omega
      have K : ¬ (i = k ∧ j = k) := by omega
      simp [h,H,K]
  simp_rw [E,sum_sub_distrib]
  have D : ∑ i ∈ range n, ∑ j ∈ range n, (if i = k ∧ j = k then (1:ℝ) else 0) = 1 := by
    simp_rw [ite_and]
    simp [sum_ite_irrel, hk, sum_ite_eq']
  rw [D]
  unfold crossing
  have A : (range n).filter (· ≤ k) = range (k+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have B : (range n).filter (fun j => k ≤ j) = Ico k n := by ext j; simp [and_comm]
  simp_rw [ite_and,sum_ite_irrel,← sum_filter]
  simp only [sum_const_zero]
  rw [← sum_filter,A]
  simp_rw [B]

theorem right_exact (n k : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, if k < i ∧ i < j
      then 1 / ((j-k+1:ℕ):ℝ) else 0) = rightSide n k := by
  rw [sum_comm]
  unfold rightSide
  have E (j : ℕ) (hj : j ∈ range n) :
      (range n).filter (fun i => k < i ∧ i < j) = Ico (k+1) j := by
    have := mem_range.mp hj
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  calc
    _ = ∑ j ∈ range n, (j-k-1:ℕ) / ((j-k+1:ℕ):ℝ) := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter,E j hj,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.sub_add_eq]
      ring
    _ = _ := by
      have H : (range n).filter (fun j => k+1 ≤ j) = Ico (k+1) n := by ext j; simp [and_comm]
      rw [← H,sum_filter]
      apply sum_congr rfl
      intro j _
      split
      · rfl
      · simp [show j-k-1=0 by omega]

theorem left_exact {n k : ℕ} (hk : k < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i < j ∧ j < k
      then 1 / ((k-i+1:ℕ):ℝ) else 0) = leftSide k := by
  unfold leftSide
  have E (i : ℕ) :
      (range n).filter (fun j => i < j ∧ j < k) = Ico (i+1) k := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  calc
    _ = ∑ i ∈ range n, (k-i-1:ℕ) / ((k-i+1:ℕ):ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,E i,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.sub_add_eq]
      ring
    _ = _ := by
      have H : (range n).filter (fun i => i < k) = range k := by
        ext i
        simp only [mem_filter,mem_range]
        omega
      rw [← H,sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · rfl
      · simp [show k-i-1=0 by omega]

theorem decomposition {n k : ℕ} (hk : k < n) :
    total n k = 2 * (crossing n k - 1 + rightSide n k + leftSide k) := by
  unfold total
  simp_rw [term_split,sum_add_distrib,crossing_exact hk,right_exact,left_exact hk]

theorem textbook_bound {n : ℕ} (k : Fin n) :
    mean (totalX k) ≤ 2 * (crossing n k.val + rightSide n k.val + leftSide k.val) := by
  rw [total_expectation,decomposition k.isLt]
  linarith


theorem crossing_le {n k : ℕ} (hk : k < n) :
    crossing n k ≤ n := by
  let s := (range (k+1)) ×ˢ (Ico k n)
  let d (x : ℕ × ℕ) := x.2-x.1
  have H (x : ℕ × ℕ) (hx : x ∈ s) : d x ∈ range n := by
    obtain ⟨_,hj⟩ := mem_product.mp hx
    have := (mem_Ico.mp hj).2
    exact mem_range.mpr (by unfold d; omega)
  have hc (z : ℕ) :
      ((s.filter (fun x => d x = z)).card : ℝ) ≤ ((z+1:ℕ):ℝ) := by
    have F (x : ℕ × ℕ) (hx : x ∈ s.filter (fun x => d x = z)) :
        x.1 ≤ k ∧ k ≤ x.2 ∧ x.2-x.1 = z := by
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨a,c⟩ := mem_product.mp a
      exact ⟨Nat.lt_succ_iff.mp (mem_range.mp a),(mem_Ico.mp c).1,b⟩
    have Q : (s.filter (fun x => d x = z)).card ≤ (range (z+1)).card := by
      apply card_le_card_of_injOn (fun x => k-x.1)
      · intro x hx
        have := F _ hx
        exact mem_range.mpr (by omega)
      · rintro ⟨i,j⟩ hi ⟨a,b⟩ ha e
        have h₁ := F _ hi
        have h₂ := F _ ha
        dsimp only at h₁ h₂ e
        exact Prod.ext (by omega) (by omega)
    rw [card_range] at Q
    exact_mod_cast Q
  unfold crossing
  rw [← sum_product (f := fun x : ℕ × ℕ => 1 / ((d x+1:ℕ):ℝ))]
  change (∑ x ∈ s, 1 / ((d x+1:ℕ):ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to H]
  calc
    _ ≤ ∑ _ ∈ range n, (1:ℝ) := by
      apply sum_le_sum
      intro z _
      have eq : (∑ i ∈ s.filter (fun x => d x = z), 1 / ((d i+1:ℕ):ℝ)) =
            ((s.filter (fun x => d x = z)).card:ℝ) / ((z+1:ℕ):ℝ) := by
        rw [sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]),sum_const,
          nsmul_eq_mul,mul_one_div]
      rw [eq,div_le_iff₀ (by positivity),one_mul]
      exact hc z
    _ = _ := by simp

theorem right_le (n k : ℕ) : rightSide n k ≤ (n-k-1:ℕ) := by
  unfold rightSide
  calc
    _ ≤ ∑ _ ∈ Ico (k+1) n, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (show j-k-1 ≤ j-k+1 by omega)
    _ = _ := by simp [Nat.sub_add_eq]

theorem left_le (k : ℕ) : leftSide k ≤ k := by
  unfold leftSide
  calc
    _ ≤ ∑ _ ∈ range k, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (show k-i-1 ≤ k-i+1 by omega)
    _ = _ := by simp

/-- 9-4(c). Sum over the diagonals crossing the target and use unit
bounds on the two one-sided terms. -/
theorem total_linear {n : ℕ} (k : Fin n) : mean (totalX k) ≤ 4*n := by
  have A := textbook_bound k
  have B := crossing_le k.isLt
  have C := right_le n k.val
  have D := left_le k.val
  have N : ((n-k.val-1:ℕ):ℝ) + k.val ≤ n := by
    exact_mod_cast (show (n-k.val-1)+k.val ≤ n by have := k.isLt; omega)
  linarith

end
end CLRS.OrderStats.Alt
