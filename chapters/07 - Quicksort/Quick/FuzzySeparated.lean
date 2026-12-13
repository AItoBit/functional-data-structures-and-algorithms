import Quick.FuzzyExpected
import Mathlib.Analysis.Asymptotics.Theta

namespace CLRS.Quick.Fuzzy
open Finset
variable {α : Type*} [LinearOrder α]

def Separated (xs : List (Interval α)) :=
  xs.Pairwise (fun i j => i.hi < j.lo)

theorem cut_eq_start (l x : α) (xs : List (Interval α))
    (h : ∀ q ∈ xs, l ≤ q.hi → x ≤ q.hi) :
    cut l x xs = x := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [cut]
    have hr : (if l ≤ q.hi then min x q.hi else x) = x := by
      split
      · exact min_eq_left (h q (by simp) ‹_›)
      · rfl
    rw [hr]
    exact ih fun r hr => h r (by simp [hr])

theorem separated_pivot {xs : List (Interval α)} (h : Separated xs)
    (j : Fin xs.length) : pivot (xs.get j) xs = (xs.get j).hi := by
  apply cut_eq_start
  intro q hq hq'
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  rcases lt_trichotomy i j with hi|hi|hi
  · exact False.elim ((not_lt_of_ge hq') (List.pairwise_iff_get.mp h i j hi))
  · simp [hi]
  · exact (List.pairwise_iff_get.mp h j i hi).le.trans (xs.get i).proper

theorem separated_sizes {xs : List (Interval α)} (h : Separated xs)
    (j : Fin xs.length) :
    (left (pivot (xs.get j) xs) xs).length = j.val ∧
    (right (pivot (xs.get j) xs) xs).length = j.rev.val := by
  rw [separated_pivot h j]
  have ltL (i : Fin xs.length) : (xs.get i).hi < (xs.get j).hi ↔ i < j := by
    constructor
    · intro hi
      apply lt_of_not_ge
      intro hj
      rcases lt_or_eq_of_le hj with hj|hj
      · exact (not_lt_of_ge ((List.pairwise_iff_get.mp h j i hj).le.trans (xs.get i).proper)) hi
      · subst i; exact lt_irrefl _ hi
    · intro hi
      exact (List.pairwise_iff_get.mp h i j hi).trans_le (xs.get j).proper
  have ltR (i : Fin xs.length) : (xs.get j).hi < (xs.get i).lo ↔ j < i := by
    constructor
    · intro hi
      apply lt_of_not_ge
      intro hj
      rcases lt_or_eq_of_le hj with hj|hj
      · exact (not_lt_of_ge ((xs.get i).proper.trans
              ((List.pairwise_iff_get.mp h i j hj).le.trans (xs.get j).proper))) hi
      · subst i; exact (not_lt_of_ge (xs.get j).proper) hi
    · exact List.pairwise_iff_get.mp h j i
  constructor
  · unfold left
    conv => lhs; arg 1; arg 2; rw [← List.ofFn_get xs]
    rw [filter_length,show (univ.filter fun i => (xs.get i).hi < (xs.get j).hi) = Iio j by
      ext i; simpa only [mem_filter,mem_univ,true_and,mem_Iio] using ltL i,Fin.card_Iio]
  · unfold right
    conv => lhs; arg 1; arg 2; rw [← List.ofFn_get xs]
    rw [filter_length,show (univ.filter fun i => (xs.get j).hi < (xs.get i).lo) = Ioi j by
      ext i; simpa only [mem_filter,mem_univ,true_and,mem_Ioi] using ltR i,Fin.card_Ioi,Fin.val_rev]
    omega

noncomputable section

def exactCost (n : ℕ) := budget n - 3*(n:ℝ)

theorem exact_recurrence {n : ℕ} (hn : 0 < n) :
    exactCost n = n + (∑ j : Fin n, (exactCost j.val + exactCost j.rev.val)) / n := by
  have e (j : Fin n) : exactCost j.val + exactCost j.rev.val =
      budget j.val + budget j.rev.val - 3*((n:ℝ)-1) := by
    unfold exactCost
    have e₁ : j.val + j.rev.val + 1 = n := by rw [Fin.val_rev]; omega
    have e₂ : (j.val:ℝ) + (j.rev.val:ℝ) + 1 = n := by exact_mod_cast e₁
    linarith
  simp_rw [e]
  rw [sum_sub_distrib,rank_budget_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnR : (n:ℝ) ≠ 0 := by positivity
  field_simp [hnR]
  have b := budget_eq n
  unfold exactCost
  linarith

theorem expected_separated (xs : List (Interval α)) (h : Separated xs) :
    expected xs = exactCost xs.length := by
  classical
  by_cases hn : xs.length = 0
  · rw [expected.eq_def,dif_pos hn,hn]
    simp [exactCost,budget]
  rw [expected.eq_def,dif_neg hn,exact_recurrence (Nat.pos_of_ne_zero hn)]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j _
  have ⟨a,b⟩ := separated_sizes h j
  rw [expected_separated (left (pivot (xs.get j) xs) xs) (List.Pairwise.sublist List.filter_sublist h),a]
  rw [expected_separated (right (pivot (xs.get j) xs) xs) (List.Pairwise.sublist List.filter_sublist h),b]
termination_by xs.length
decreasing_by
  · exact (smaller (List.get_mem xs j)).1
  · exact (smaller (List.get_mem xs j)).2

end
end CLRS.Quick.Fuzzy

namespace CLRS.Quick.Fuzzy

open Filter Asymptotics
variable {α : Type*} [LinearOrder α]

theorem expected_nonneg (xs : List (Interval α)) :
    0 ≤ expected xs := by
  rw [expected.eq_def]
  split
  · exact le_rfl
  · apply add_nonneg (by positivity)
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun i _ => add_nonneg (expected_nonneg _) (expected_nonneg _)
termination_by xs.length
decreasing_by
  · exact (smaller (List.get_mem xs i)).1
  · exact (smaller (List.get_mem xs i)).2

theorem upper_nlogn (input : ℕ → List (Interval α)) (hs : ∀ n, (input n).length = n) :
    (fun n => expected (input n)) =O[atTop] (fun n : ℕ => n * Real.log n) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 8
  filter_upwards [ht.eventually_ge_atTop (1:ℝ),eventually_ge_atTop 1] with n a b
  rw [Real.norm_of_nonneg (expected_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)*Real.log n)]
  have h := expected_log_bound (input n)
  rw [hs] at h
  have hb : (1:ℝ) ≤ n := by exact_mod_cast b
  exact h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr a)])

theorem separated_nlogn (input : ℕ → List (Interval α)) (hs : ∀ n, (input n).length = n)
    (sp : ∀ n, Separated (input n)) :
    (fun n => expected (input n)) =Θ[atTop] (fun n : ℕ => n * Real.log n) := by
  refine ⟨upper_nlogn input hs,IsBigO.of_bound 1 ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (3:ℝ),eventually_ge_atTop 1] with n a b
  rw [Real.norm_of_nonneg (expected_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)*Real.log n),
    one_mul,expected_separated _ (sp n),hs,exactCost,budget]
  have h := (Real.log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ (n:ℝ)+1)).trans
    (H_bounds n).1
  nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n by positivity),
    mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ n by positivity), H_nonneg n]

def points (n : ℕ) : List (Interval ℕ) :=
  List.ofFn (fun j : Fin n => ⟨j.val,j.val,le_rfl⟩)

theorem points_separated (n : ℕ) : Separated (points n) := by
  apply List.pairwise_iff_get.mpr
  intro i j h
  simpa only [points,List.get_ofFn,Fin.lt_def] using h

/-- A family of singleton intervals attains the logarithmic factor. -/
theorem tight_example :
    (fun n => expected (points n)) =Θ[atTop] (fun n : ℕ => n * Real.log n) :=
  separated_nlogn points (by intro n; simp [points]) points_separated

end CLRS.Quick.Fuzzy

namespace CLRS.Quick.Fuzzy

open Finset
noncomputable section

theorem H_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ H n := by
  unfold H
  have t := single_le_sum (f:=fun i : ℕ => ((i:ℝ)+1)⁻¹)
    (fun _ _ => by positivity) (mem_range.mpr hn)
  norm_num at t
  exact t

theorem exactCost_mono : Monotone exactCost := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [exactCost,budget,H]
  have h := H_one_le n (Nat.pos_of_ne_zero hn)
  have he : exactCost (n+1) = exactCost n + 2*H n - 1 + 2*((n:ℝ)+1)⁻¹ := by
    unfold exactCost budget
    rw [H_succ,Nat.cast_succ]
    have hn' : 0 < (n:ℝ)+1 := by positivity
    field_simp [hn'.ne']
    ring
  rw [he]
  linarith [inv_nonneg.mpr (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)]

variable {α : Type*} [LinearOrder α]

/-- Every input is bounded by the very same expectation attained on
separated point intervals. -/
theorem expected_sharp_bound (xs : List (Interval α)) :
    expected xs ≤ exactCost xs.length := by
  classical
  by_cases hn : xs.length = 0
  · rw [expected.eq_def,dif_pos hn,hn]
    simp [exactCost,budget]
  obtain ⟨e,hs⟩ := rank_sizes xs
  rw [expected.eq_def,dif_neg hn,exact_recurrence (Nat.pos_of_ne_zero hn)]
  rw [← Equiv.sum_comp e (fun i => expected (left (pivot (xs.get i) xs) xs) +
      expected (right (pivot (xs.get i) xs) xs))]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  exact add_le_add
    ((expected_sharp_bound _).trans (exactCost_mono (hs j).1))
    ((expected_sharp_bound _).trans (exactCost_mono (hs j).2))
termination_by xs.length
decreasing_by
  · exact (smaller (List.get_mem xs (e j))).1
  · exact (smaller (List.get_mem xs (e j))).2

end
end CLRS.Quick.Fuzzy
