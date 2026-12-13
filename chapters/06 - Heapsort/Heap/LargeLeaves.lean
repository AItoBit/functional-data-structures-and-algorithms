import Heap.Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace CLRS.Heap.Geometry
open Finset

/-- At most two thirds of any ancestor-closed set can lie in the leaf
suffix. Separate even and odd leaves to get two injections into its
internal part. -/
theorem large_leaves {n : ℕ} (s : Finset ℕ)
    (bounds : ∀ i ∈ s, 1 ≤ i ∧ i ≤ n)
    (closed : ∀ i ∈ s, 2 ≤ i → parent i ∈ s) (hn : 2 ≤ n) :
    3 * (s.filter fun i => n/2 < i).card ≤ 2 * s.card := by
  let l := s.filter fun i => n/2 < i
  let b := s.filter fun i => ¬ n/2 < i
  let e := l.filter fun i => i%2 = 0
  let o := l.filter fun i => ¬ i%2 = 0
  have ep : e.card + o.card = l.card := filter_card_add_filter_neg_card_eq_card _
  have bp : l.card + b.card = s.card := filter_card_add_filter_neg_card_eq_card _
  have mapped (i : ℕ) (hi : i ∈ l) : parent i ∈ b := by
    obtain ⟨hs,hg⟩ := mem_filter.mp hi
    have hu := (bounds i hs).2
    have hp : 2 ≤ i := by omega
    exact mem_filter.mpr ⟨closed i hs hp, by unfold parent; omega⟩
  have eb : e.card ≤ b.card := by
    apply card_le_card_of_injOn parent
    · intro i hi
      exact mapped i (mem_filter.mp hi).1
    · intro i hi j hj h
      have ei := (mem_filter.mp hi).2
      have ej := (mem_filter.mp hj).2
      unfold parent at h
      omega
  have ob : o.card ≤ b.card := by
    apply card_le_card_of_injOn parent
    · intro i hi
      exact mapped i (mem_filter.mp hi).1
    · intro i hi j hj h
      have ei := (mem_filter.mp hi).2
      have ej := (mem_filter.mp hj).2
      unfold parent at h
      omega
  change 3*l.card ≤ _
  omega

end CLRS.Heap.Geometry

namespace CLRS.Heap.Geometry
open Finset

/-- Distinct removed positions with depth bounded by their repair charge
force logarithmic average charge when there are linearly many removals. -/
theorem removed_depth_budget {n : ℕ} (hn : 512 ≤ n) (s : Finset ℕ)
    
    (many : n ≤ 8*s.card) :
    n * Nat.log 2 n ≤ 32 * (∑ i ∈ s, Nat.log 2 i) := by
  let L := Nat.log 2 n
  let h := L-4
  have hl : 9 ≤ L := Nat.le_log_of_pow_le (by decide) (by exact hn)
  have he : h+4 = L := by unfold h; omega
  have hp : 16 * 2^h ≤ n := by
    have e : 2^h * 2^4 = 2^L := by rw [← Nat.pow_add, he]
    rw [Nat.mul_comm 16, show (16:ℕ) = 2^4 by decide,e]
    exact Nat.pow_log_le_self _ (by omega)
  let a := s.filter fun i => Nat.log 2 i < h
  let b := s.filter fun i => ¬ Nat.log 2 i < h
  have count : a.card + b.card = s.card := filter_card_add_filter_neg_card_eq_card _
  have small : a.card ≤ 2^h := by
    rw [← card_range (2^h)]
    apply card_le_card
    intro i hi
    have hm := mem_filter.mp hi
    exact mem_range.mpr (Nat.lt_pow_of_log_lt (by decide) hm.2)
  have large : n ≤ 16 * b.card := by omega
  have cost : b.card * h ≤ ∑ i ∈ s, Nat.log 2 i := by
    calc
      _ = ∑ _i ∈ b, h := by simp
      _ ≤ ∑ i ∈ b, Nat.log 2 i :=
        sum_le_sum fun i hi => Nat.le_of_not_gt (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have e : L ≤ 2*h := by omega
  calc
    _ ≤ n * (2*h) := Nat.mul_le_mul_left _ e
    _ ≤ (16*b.card)*(2*h) := Nat.mul_le_mul_right _ large
    _ = 32 * (b.card*h) := by change (16*b.card)*(2*h) = (16*2)*(b.card*h); ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ cost

end CLRS.Heap.Geometry
