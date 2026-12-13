import OrderStats.AltSums
import OrderStats.RandomMean

/-! Conditional averaging of the rank-span law over the first pivot. -/
namespace CLRS.OrderStats.Alt
open Finset
noncomputable section

def survives (k i j x : ℕ) : Prop := x < min k i ∨ max k j < x
instance (k i j x : ℕ) : Decidable (survives k i j x) := inferInstanceAs (Decidable (_ ∨ _))

def keep (k i j x : ℕ) : ℝ := if survives k i j x then weight k i j else 0

theorem keep_left {n k x : ℕ} (h : k < x) (hx : x < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, keep k i j x) = ∑ i ∈ range x, ∑ j ∈ range x, weight k i j := by
  have E (i j : ℕ) : keep k i j x = if i < x ∧ j < x then weight k i j else 0 := by
    by_cases H : i < j
    · have eq : survives k i j x ↔ i < x ∧ j < x := by
        unfold survives
        rw [lt_min_iff,max_lt_iff]
        omega
      simp only [keep,eq]
    · simp [keep,weight,H]
  simp_rw [E,ite_and,sum_ite_irrel,sum_const_zero]
  have F : (range n).filter (· < x) = range x := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,F]
  simp_rw [← sum_filter,F]

theorem keep_right {n k x : ℕ} (h : x < k) (hx : x < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, keep k i j x) =
      ∑ i ∈ range (n-1-x), ∑ j ∈ range (n-1-x), weight (k-(x+1)) i j := by
  have E (i j : ℕ) : keep k i j x = if x < i ∧ x < j then weight k i j else 0 := by
    by_cases H : i < j
    · have eq : survives k i j x ↔ x < i ∧ x < j := by
        unfold survives
        rw [lt_min_iff,max_lt_iff]
        omega
      simp only [keep,eq]
    · simp [keep,weight,H]
  simp_rw [E,ite_and,sum_ite_irrel,sum_const_zero]
  have F : (range n).filter (x < ·) = Ico (x+1) n := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,F]
  simp_rw [← sum_filter,F]
  have E' : n = n-1-x+(x+1) := by omega
  have G (f : ℕ → ℝ) :
      ∑ i ∈ Ico (x+1) n, f i = ∑ i ∈ range (n-1-x), f (i+(x+1)) := by
    calc
      _ = ∑ i ∈ Ico (0+(x+1)) ((n-1-x)+(x+1)), f i := by rw [zero_add, ← E']
      _ = _ := by rw [← sum_Ico_add' f 0 (n-1-x) (x+1), ← range_eq_Ico]
  rw [G (fun i => ∑ j ∈ Ico (x+1) n, weight k i j)]
  apply sum_congr rfl
  intro i _
  rw [G (fun j => weight k (i+(x+1)) j)]
  apply sum_congr rfl
  intro j _
  have K : k = (k-(x+1))+(x+1) := by omega
  conv_lhs => rw [K]
  simp [weight, max_add_add_right,min_add_add_right]

theorem keep_equal (n k : ℕ) : (∑ i ∈ range n, ∑ j ∈ range n, keep k i j k) = 0 := by
  have H (i j : ℕ) : ¬ survives k i j k := by
    unfold survives
    exact not_or.mpr ⟨not_lt.mpr (min_le_left _ _), not_lt.mpr (le_max_left _ _)⟩
  simp [keep,H]

theorem continuation {n k x : ℕ} (hx : x < n) :
    2 * (∑ i ∈ range n, ∑ j ∈ range n, keep k i j x) =
      total (nextSize n k x) (nextRank k x) := by
  rcases lt_trichotomy k x with h|rfl|h
  · rw [keep_left h hx]
    simp [nextSize,nextRank,h,total]
  · rw [keep_equal]
    simp [nextSize,total]
  · rw [keep_right h hx]
    simp [nextSize,nextRank,h,not_lt.mpr h.le,total]

private theorem span_inside {n k i j : ℕ} (hk : k < n) (_hi : i < n) (hj : j < n) :
    (range n).filter (fun x => ¬ survives k i j x) = Icc (min k i) (max k j) := by
  ext x
  simp only [mem_filter,mem_range,mem_Icc,survives,not_or,not_lt]
  have H := max_lt hk hj
  omega

theorem sum_kept {n k i j : ℕ} (hk : k < n) (hi : i < n) (hj : j < n) :
    (∑ x ∈ range n, keep k i j x) =
      (n:ℝ) * weight k i j - (if i < j then 1 else 0) := by
  by_cases h : i < j
  · let d := max k j-min k i+1
    have e : (Icc (min k i) (max k j)).card = d := by
      rw [Nat.card_Icc]
      have q : min k i ≤ max k j := (min_le_left ..).trans (le_max_left ..)
      unfold d
      omega
    have e' : ((range n).filter (survives k i j)).card + d = n := by
      rw [← e,← span_inside hk hi hj,filter_card_add_filter_neg_card_eq_card,card_range]
    have hpos : (0:ℝ) < d := by
      have H : 0 < d := by unfold d; omega
      exact_mod_cast H
    unfold keep
    rw [← sum_filter,sum_const,nsmul_eq_mul,weight,if_pos h,if_pos h]
    change (((range n).filter (survives k i j)).card:ℝ) * (1/(d:ℝ)) = (n:ℝ) * (1/(d:ℝ)) - 1
    have eR : (((range n).filter (survives k i j)).card:ℝ) + d = n := by exact_mod_cast e'
    field_simp
    linarith
  · simp [keep,weight,h]

theorem pair_count (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then (1:ℝ) else 0) =
      (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have H (j : ℕ) (hj : j ∈ range (n+1)) : ¬ n < j := by
      have := mem_range.mp hj
      omega
    rw [sum_eq_zero (fun j hj => if_neg (H j hj)),add_zero]
    simp_rw [sum_range_succ]
    have E (i : ℕ) (hi : i ∈ range n) : (if i < n then (1:ℝ) else 0) = 1 :=
      if_pos (mem_range.mp hi)
    rw [sum_congr rfl (fun i hi => by rw [E i hi]),sum_add_distrib,ih]
    simp [Nat.cast_add]
    ring

theorem total_recurrence {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    total n k = (n:ℝ)-1 + (∑ x ∈ range n, total (nextSize n k x) (nextRank k x)) / n := by
  have H : (∑ x ∈ range n, total (nextSize n k x) (nextRank k x)) =
      (n:ℝ) * total n k - (n:ℝ)*((n:ℝ)-1) := by
    rw [sum_congr rfl (fun x hx => (continuation (mem_range.mp hx)).symm),← mul_sum,
      sum_comm]
    have E (i : ℕ) (_hi : i ∈ range n) :
        (∑ x ∈ range n, ∑ j ∈ range n, keep k i j x) =
          ∑ j ∈ range n, ∑ x ∈ range n, keep k i j x := sum_comm
    rw [sum_congr rfl E]
    have J (i : ℕ) (hi : i ∈ range n) :
        (∑ j ∈ range n, ∑ x ∈ range n, keep k i j x) =
          ∑ j ∈ range n, ((n:ℝ)*weight k i j - (if i < j then 1 else 0)) := by
      exact sum_congr rfl (fun j hj => sum_kept hk (mem_range.mp hi) (mem_range.mp hj))
    rw [sum_congr rfl J]
    simp_rw [sum_sub_distrib,← mul_sum,pair_count,total]
    ring
  rw [H]
  have h : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring


theorem total_eq_meanRank (n k : ℕ) (valid : k < n ∨ n = 0) :
    total n k = RandomSelect.meanRank n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,total,RandomSelect.meanRank_zero]
    have hk := valid.resolve_right hn
    rw [total_recurrence (by omega) hk, RandomSelect.meanRank_recurrence n k (by omega) hk]
    congr 2
    apply sum_congr rfl
    intro x hx
    have H := mem_range.mp hx
    apply ih
    · unfold nextSize
      split_ifs <;> omega
    · unfold nextSize nextRank
      split_ifs <;> omega

/-- Problem 9-4(d). The indicator calculation equals the expected
comparison count of Lomuto randomized selection with distinct keys. -/
theorem actual_indicator_mean {α : Type*} [LinearOrder α] (p t r : ℕ)
    (A : CLRS.Quick.Core.Arr α) (hp : 0 < p) (pt : p ≤ t) (tr : t ≤ r)
    (distinct : CLRS.Quick.Core.DistinctOn p r A) :
    RandomSelect.expected p t r A =
      CLRS.Quick.Expect.mean (totalX (⟨t-p,by omega⟩ : Fin (r+1-p))) := by
  rw [total_expectation, total_eq_meanRank _ _ (Or.inl (by omega))]
  exact RandomSelect.expected_eq p t r A hp pt distinct

theorem actual_linear {α : Type*} [LinearOrder α] (p t r : ℕ)
    (A : CLRS.Quick.Core.Arr α) (hp : 0 < p) (pt : p ≤ t) (tr : t ≤ r)
    (distinct : CLRS.Quick.Core.DistinctOn p r A) :
    RandomSelect.expected p t r A ≤ 4*((r+1-p:ℕ):ℝ) := by
  rw [actual_indicator_mean p t r A hp pt tr distinct]
  exact total_linear _

end
end CLRS.OrderStats.Alt
