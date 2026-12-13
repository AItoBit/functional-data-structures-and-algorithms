import Quick.Equal
import Quick.ExpectRates
import Quick.ExpectRecurrence

/-! # Expected comparison accounting with ties -/
namespace CLRS.Quick.Equal
open Finset
variable {α : Type*} [LinearOrder α]

def low (x : α) (xs : List α) := xs.filter (fun y => decide (y < x))
def high (x : α) (xs : List α) := xs.filter (fun y => decide (x < y))

theorem split_low (x : α) (xs : List α) : (split x xs).low = low x xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp [low,high] at ih
    by_cases h : a < x
    · simp [split,low,h,ih]
    · by_cases g : x < a <;> simp [split,low,h,g,ih]

theorem split_high (x : α) (xs : List α) : (split x xs).high = high x xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp [low,high] at ih
    by_cases h : x < a
    · simp [split,high,h,not_lt_of_ge h.le,ih]
    · by_cases g : a < x <;> simp [split,high,h,g,ih]

theorem low_shrinks {xs : List α} (i : Fin xs.length) :
    (low xs[i.val] xs).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨xs[i.val], List.getElem_mem i.isLt, by simp⟩

theorem high_shrinks {xs : List α} (i : Fin xs.length) :
    (high xs[i.val] xs).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨xs[i.val], List.getElem_mem i.isLt, by simp⟩

theorem rank_bounds {xs : List α} (s : xs.Pairwise (· ≤ ·)) (i : Fin xs.length) :
    (low xs[i.val] xs).length ≤ i.val ∧ (high xs[i.val] xs).length ≤ xs.length-1-i.val := by
  have cmp := List.pairwise_iff_getElem.mp s
  constructor
  · have h : (xs.drop i.val).filter (fun a => decide (a < xs[i.val])) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      obtain ⟨j,hj,e⟩ := List.mem_drop_iff_getElem.mp ha
      subst a
      have z : xs[i.val] ≤ xs[i.val+j] := by
        by_cases q : j = 0
        · subst j; simp
        · exact cmp _ _ i.isLt (by omega) (by omega)
      simpa using not_lt_of_ge z
    unfold low
    conv => lhs; arg 1; arg 2; rw [← List.take_append_drop i.val xs]
    rw [List.filter_append,h,List.append_nil]
    exact (List.length_filter_le _ _).trans (by simp)
  · have h : (xs.take (i.val+1)).filter (fun a => decide (xs[i.val] < a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      obtain ⟨j,hj,e⟩ := List.mem_take_iff_getElem.mp ha
      subst a
      have z : xs[j] ≤ xs[i.val] := by
        by_cases q : j = i.val
        · subst j; exact le_rfl
        · exact cmp _ _ (by omega) i.isLt (by omega)
      simpa using not_lt_of_ge z
    unfold high
    conv => lhs; arg 1; arg 2; rw [← List.take_append_drop (i.val+1) xs]
    rw [List.filter_append,h,List.nil_append]
    exact (List.length_filter_le _ _).trans (by simp; omega)


/-- Exact expected number of classifications. Every pivot occurrence
is selected with probability 1/n and the recursive draws are fresh. -/
noncomputable def expected (xs : List α) : ℝ :=
  if xs.length = 0 then 0 else
    (xs.length-1 : ℕ) + (∑ i : Fin xs.length,
      (expected (low xs[i.val] xs) + expected (high xs[i.val] xs))) / xs.length
termination_by xs.length
decreasing_by all_goals first | exact low_shrinks i | exact high_shrinks i

theorem expect_bound (F : ℕ → ℝ) (zero : 0 ≤ F 0) (mono : Monotone F)
    (step : ∀ n : ℕ, 0 < n →
      (n-1 : ℕ) + (∑ i : Fin n, (F i.val + F i.rev.val)) / n ≤ F n)
    (xs : List α) (s : xs.Pairwise (· ≤ ·)) :
    expected xs ≤ F xs.length := by
  rw [expected]
  split
  · rename_i h
    simpa [h] using zero
  · rename_i h
    apply le_trans _ (step _ (Nat.pos_of_ne_zero h))
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i _
    have ls := s.sublist (List.filter_sublist (p:=fun y => decide (y < xs[i.val])))
    have hs := s.sublist (List.filter_sublist (p:=fun y => decide (xs[i.val] < y)))
    obtain ⟨a,b⟩ := rank_bounds s i
    exact add_le_add ((expect_bound F zero mono step _ ls).trans (mono a))
      ((expect_bound F zero mono step _ hs).trans (mono (by simpa [Fin.rev,high,Nat.sub_sub,Nat.add_comm] using b)))
termination_by xs.length
decreasing_by all_goals first | exact low_shrinks i | exact high_shrinks i

open CLRS.Quick.Expect in
/-- Equal keys can only decrease the number of classifications in
expectation relative to the distinct-key formula. -/
theorem expect_distinct_bound (xs : List α) (s : xs.Pairwise (· ≤ ·)) :
    expected xs ≤ cost xs.length := by
  apply expect_bound cost (by rw [cost_zero]) cost_mono _ xs s
  intro n hn
  rw [sum_add_distrib, show (∑ i : Fin n, cost i.rev.val) =
    ∑ i : Fin n, cost i.val from Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i => cost i.val),
    Fin.sum_univ_eq_sum_range, ← two_mul]
  have h : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  rw [h, recurrence hn]
  apply le_of_eq
  ring


omit [LinearOrder α] in
theorem sum_positions (f : α → ℝ) (xs : List α) :
    (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
      List.getElem_cons_zero,List.getElem_cons_succ,List.map_cons,List.sum_cons,ih]

theorem expect_perm {xs ys : List α} (perm : xs.Perm ys) : expected xs = expected ys := by
  rw [expected,expected]
  have size := perm.length_eq
  by_cases z : xs.length = 0
  · rw [if_pos z,if_pos (size ▸ z)]
  · rw [if_neg z,if_neg (size ▸ z)]
    let f (z : α) := expected (low z ys) + expected (high z ys)
    have h : (∑ i : Fin xs.length, (expected (low xs[i.val] xs) + expected (high xs[i.val] xs))) =
        ∑ i : Fin ys.length, f ys[i.val] := by
      calc
        _ = ∑ i : Fin xs.length, f xs[i.val] := by
          apply sum_congr rfl
          intro i _
          exact congrArg₂ (· + ·)
            (expect_perm (perm.filter (fun y => decide (y < xs[i.val]))))
            (expect_perm (perm.filter (fun y => decide (xs[i.val] < y))))
        _ = _ := by rw [sum_positions,sum_positions,(perm.map f).sum_eq]
    change _ = _ at h
    rw [h,size]
termination_by xs.length
decreasing_by all_goals first | exact low_shrinks i | exact high_shrinks i

theorem chosen_blocks (x : α) (xs : List α) (i : ℕ) :
    let c := choose x xs i
    let b := partition c.1 c.2
    b.low.Perm (low c.1 (x::xs)) ∧ b.high.Perm (high c.1 (x::xs)) := by
  let c := choose x xs i
  have h := choose_perm x xs i
  change (c.1::c.2).Perm (x::xs) at h
  change (split c.1 c.2).low.Perm _ ∧ (split c.1 c.2).high.Perm _
  rw [split_low,split_high]
  exact ⟨by simpa [low] using h.filter (fun y => decide (y < c.1)),
    by simpa [high] using h.filter (fun y => decide (c.1 < y))⟩

theorem expect_bound_all (xs : List α) : expected xs ≤ Expect.cost xs.length := by
  let sorted := xs.mergeSort (fun a b => decide (a ≤ b))
  have p : sorted.Perm xs := List.mergeSort_perm _ _
  have s : sorted.Pairwise (· ≤ ·) := by
    simpa [sorted] using List.sorted_mergeSort
      (le := fun (a b : α) => decide (a ≤ b))
      (fun a b c hab hbc => by simpa using (of_decide_eq_true hab).trans (of_decide_eq_true hbc))
      (fun a b => by simpa using le_total a b) xs
  rw [← expect_perm p,← p.length_eq]
  exact expect_distinct_bound sorted s


/-- The expected-cost equation uses precisely the two strict recursive
calls of the executable partition procedure, with a uniform index i. -/
theorem expected_step_actual (x : α) (xs : List α) :
    expected (x::xs) = xs.length + (∑ i : Fin ((x::xs).length),
      let b := randomPartition x xs i
      expected b.low + expected b.high) / (x::xs).length := by
  rw [expected,if_neg (by simp)]
  simp only [List.length_cons,Nat.add_sub_cancel]
  congr 1
  apply congrArg (fun w : ℝ => w / (↑(xs.length+1):ℝ))
  apply sum_congr rfl
  intro i _
  obtain ⟨h₁,h₂⟩ := chosen_blocks x xs i
  have p : (choose x xs i).1 = (x::xs)[i.val] := by
    simp [choose,Nat.mod_eq_of_lt i.isLt,List.getElem?_eq_getElem (l := x::xs) i.isLt]
  rw [p] at h₁ h₂
  unfold randomPartition
  dsimp only
  rw [p]
  exact congrArg₂ (· + ·) (expect_perm h₁).symm (expect_perm h₂).symm

theorem expected_nonneg (xs : List α) : 0 ≤ expected xs := by
  rw [expected]
  split
  · exact le_rfl
  · exact add_nonneg (Nat.cast_nonneg _) (div_nonneg
      (sum_nonneg fun i _ => add_nonneg (expected_nonneg _) (expected_nonneg _))
      (Nat.cast_nonneg _))
termination_by xs.length
decreasing_by all_goals first | exact low_shrinks i | exact high_shrinks i

open Asymptotics Filter in
/-- Uniform in the choice of input multiset at each length. At most two
key comparisons per classification give the same asymptotic upper bound. -/
theorem expected_log_bound (A : ℕ → List α) (len : ∀ n, (A n).length = n) :
    (fun n => 2 * expected (A n)) =O[atTop] (fun n : ℕ => (n:ℝ)*Real.log n) := by
  have h : (fun n => expected (A n)) =O[atTop] Expect.cost := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    have H := expect_bound_all (A n)
    rw [len] at H
    rw [Real.norm_of_nonneg (expected_nonneg _),
      Real.norm_of_nonneg ((expected_nonneg _).trans H),one_mul]
    exact H
  exact (h.const_mul_left 2).trans Expect.cost_theta.isBigO

end CLRS.Quick.Equal
