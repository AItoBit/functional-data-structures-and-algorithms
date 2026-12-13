import Quick.Fuzzy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

namespace CLRS.Quick.Fuzzy

variable {α : Type*} [LinearOrder α]

/-- Every interval containing the pivot's lower endpoint on its right
side still has its right endpoint at or above the computed cut. -/
theorem rank_left {p : Interval α} {xs : List (Interval α)} {q : Interval α}
    (hq : q ∈ left (pivot p xs) xs) : q.lo < p.lo := by
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hq
  have hh : q.hi < pivot p xs := of_decide_eq_true hc
  by_contra! h
  exact (not_lt_of_ge ((cut_bounds p.proper xs).2.2 q hm (h.trans q.proper))) hh

theorem rank_right {p : Interval α} {xs : List (Interval α)} {q : Interval α}
    (hq : q ∈ right (pivot p xs) xs) : p.lo < q.lo :=
  (pivot_inside p xs).1.trans_lt (of_decide_eq_true (List.mem_filter.mp hq).2)

theorem common_at_cut {xs : List (Interval α)} {p : Interval α} (hp : p ∈ xs)
    {t : α} (common : ∀ q ∈ xs, Inside q t) :
    ∀ q ∈ xs, Inside q (pivot p xs) := by
  intro q hq
  have h := common p hp
  have hc := common q hq
  exact ⟨hc.1.trans (cut_common h.2 (fun r hr => (common r hr).2)),
    (cut_bounds p.proper xs).2.2 q hq (h.1.trans (hc.2))⟩

theorem common_sides {xs : List (Interval α)} {p : Interval α} (hp : p ∈ xs)
    {t : α} (common : ∀ q ∈ xs, Inside q t) :
    left (pivot p xs) xs = [] ∧ right (pivot p xs) xs = [] := by
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro q hq
    simpa using not_lt.mpr (common_at_cut hp common q hq).2
  · apply List.filter_eq_nil_iff.mpr
    intro q hq
    simpa using not_lt.mpr (common_at_cut hp common q hq).1

theorem common_linear (r : ℕ → ℕ) (d : ℕ) (xs : List (Interval α)) {t : α}
    (common : ∀ q ∈ xs, Inside q t) : (run r d xs).2 = xs.length := by
  cases xs with
  | nil => rw [run.eq_def]; rfl
  | cons q qs =>
    obtain ⟨a,b⟩ := common_sides (choose_mem r d q qs) common
    rw [run.eq_def]
    simp only [a,b]
    rw [run.eq_def (xs:=[]),run.eq_def (xs:=[])]
    simp

open Finset
noncomputable section

/-- Expected number of charged visits with a fresh uniform pivot at
every recursive call. Summation ranges over positions, with repetitions
in the input kept as distinct choices. -/
def expected (xs : List (Interval α)) : ℝ :=
  if _hn : xs.length = 0 then 0 else
    (xs.length : ℝ) + (∑ i : Fin xs.length, (
      expected (left (pivot (xs.get i) xs) xs) + expected (right (pivot (xs.get i) xs) xs))) / xs.length
termination_by xs.length
decreasing_by
  · exact (smaller (List.get_mem xs i)).1
  · exact (smaller (List.get_mem xs i)).2

theorem expected_common (xs : List (Interval α)) {t : α}
    (common : ∀ q ∈ xs, Inside q t) : expected xs = xs.length := by
  rw [expected.eq_def]
  split
  · simp [*]
  · have eq (i : Fin xs.length) :
        left (pivot (xs.get i) xs) xs = [] ∧ right (pivot (xs.get i) xs) xs = [] :=
      common_sides (List.get_mem xs i) common
    have e : expected ([] : List (Interval α)) = 0 := by rw [expected.eq_def]; rfl
    simp only [fun i => (eq i).1,fun i => (eq i).2,e,add_zero,sum_const_zero,zero_div]

end
end CLRS.Quick.Fuzzy

namespace CLRS.Quick.Fuzzy
open Finset
variable {α : Type*} [LinearOrder α]

theorem filter_length {β : Type*} {n : ℕ} (f : Fin n → β) (P : β → Prop)
    [DecidablePred P] : ((List.ofFn f).filter (fun a => decide (P a))).length =
      (univ.filter fun i => P (f i)).card := by
  rw [card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.filter_cons]
    by_cases h : P (f 0) <;> simp only [h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false,List.length_cons,ih,zero_add,Nat.add_comm]

/-- Arrange positions in nondecreasing left-endpoint order. Ties
receive arbitrary distinct ranks. The strict sides use no larger
subproblems than the two rank sides of the chosen pivot. -/
theorem rank_sizes (xs : List (Interval α)) :
    ∃ e : Equiv.Perm (Fin xs.length), ∀ j : Fin xs.length,
      (left (pivot (xs.get (e j)) xs) xs).length ≤ j.val ∧
      (right (pivot (xs.get (e j)) xs) xs).length ≤ j.rev.val := by
  let f (i : Fin xs.length) := (xs.get i).lo
  let e := Tuple.sort f
  refine ⟨e,fun j => ?_⟩
  let g (i : Fin xs.length) := xs.get (e i)
  have he : (List.ofFn g).Perm xs := by
    simpa only [List.ofFn_get] using Equiv.Perm.ofFn_comp_perm e xs.get
  let t := pivot (g j) xs
  constructor
  · change (xs.filter fun q => decide (q.hi<t)).length ≤ j.val
    rw [← (he.filter (fun q => decide (q.hi < t))).length_eq]
    rw [filter_length]
    rw [← Fin.card_Iio j]
    apply card_le_card
    intro i hi
    have h := rank_left (show g i ∈ left t xs from
      List.mem_filter.mpr ⟨List.get_mem _ _, decide_eq_true (mem_filter.mp hi).2⟩)
    exact mem_Iio.mpr (lt_of_not_ge (fun hj => (not_lt_of_ge (Tuple.monotone_sort f hj)) h))
  · change (xs.filter fun q => decide (t<q.lo)).length ≤ j.rev.val
    rw [← (he.filter (fun q => decide (t < q.lo))).length_eq]
    rw [filter_length,Fin.val_rev,show xs.length-(j.val+1)=xs.length-1-j.val by omega,← Fin.card_Ioi j]
    apply card_le_card
    intro i hi
    have h := rank_right (show g i ∈ right t xs from
      List.mem_filter.mpr ⟨List.get_mem _ _, decide_eq_true (mem_filter.mp hi).2⟩)
    exact mem_Ioi.mpr (lt_of_not_ge (fun hj => (not_lt_of_ge (Tuple.monotone_sort f hj)) h))

end CLRS.Quick.Fuzzy
