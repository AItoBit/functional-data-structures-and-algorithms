import OrderStats.DetSelect
import Mathlib.Algebra.BigOperators.Intervals

/-! # The partition certificate

A full group whose median is on the desired side contributes a half-group
of keys on that side. The possible incomplete group costs one such
contribution. Using non-strict counts permits repeated values directly.
-/
namespace CLRS.OrderStats.Det

variable {α : Type*} [LinearOrder α]

def countGE (x : α) (xs : List α) := xs.countP (fun y => decide (x ≤ y))

omit [LinearOrder α] in
theorem complement_count {p : α → Bool} (xs : List α) :
    xs.countP p + xs.countP (fun t => !(p t)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp only [List.countP_cons,h, Bool.not_false, Bool.not_true, if_true,
      if_false,Bool.false_eq_true,List.length_cons] <;> omega

theorem ge_low (x : α) (xs : List α) : countLT x xs + countGE x xs = xs.length := by
  have E : (fun y => !(decide (y < x))) = fun y : α => decide (x ≤ y) := by
    funext y
    by_cases h : y < x
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  simpa only [countLT,countGE,E] using complement_count (p:=fun y => decide (y<x)) xs

theorem middle_left {x : α} {xs : List α} (e : middle xs = some x) :
    (xs.length+1)/2 ≤ countLE x xs := by
  have h := (sorted_get_rank xs e).2
  omega

theorem middle_right {x : α} {xs : List α} (e : middle xs = some x) :
    (xs.length+1)/2 ≤ countGE x xs := by
  have h := (sorted_get_rank xs e).1
  have := ge_low x xs
  omega

/-- Turn a count of qualifying group representatives into a count of
qualifying items. A short group is charged separately. -/
theorem group_certificate (k : ℕ) (g v : α → Bool) (cs : List (List α))
    (h : ∀ l ∈ cs, ∀ x, middle l = some x → g x = true → k ≤ l.length →
      (k+1)/2 ≤ l.countP v) :
    ((k+1)/2) * ((cs.filterMap middle).countP g) ≤
      cs.flatten.countP v + ((k+1)/2) * (cs.filter (fun l => decide (l.length < k))).length := by
  induction cs with
  | nil => simp
  | cons l ls ih =>
    have H := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rw [List.countP_flatten] at H
    cases e : middle l with
    | none =>
      by_cases sh : l.length < k <;>
        simp [e,sh,List.countP_cons,List.countP_append,Nat.mul_add] <;> omega
    | some x =>
      cases hx : g x
      · by_cases sh : l.length < k <;>
          simp [e,hx,sh,List.countP_cons,List.countP_append,Nat.mul_add] <;> omega
      · by_cases sh : l.length < k
        · simp [e,hx,sh,List.countP_cons,List.countP_append,Nat.mul_add]
          omega
        · have Q := h l (by simp) x e hx (by omega)
          simp [e,hx,sh,List.countP_cons,List.countP_append,Nat.mul_add]
          omega

theorem pivot_bound (k : ℕ) (hk : 0 < k) (xs : List α) {p : α}
    (h : IsRank (medians k xs) (((medians k xs).length-1)/2) p) :
    ((k+1)/2) * (((medians k xs).length+1)/2) ≤ countLE p xs + (k+1)/2 ∧
    ((k+1)/2) * (((medians k xs).length+1)/2) ≤ countGE p xs + (k+1)/2 := by
  have H := groups_short k xs
  have L := groups_flatten k hk xs
  have hs := Nat.mul_le_mul_left ((k+1)/2) H
  rw [Nat.mul_one] at hs
  have gL : ((medians k xs).length+1)/2 ≤ countLE p (medians k xs) := by
    have := h.2
    omega
  have gR : ((medians k xs).length+1)/2 ≤ countGE p (medians k xs) := by
    have := h.1
    have := ge_low p (medians k xs)
    omega
  constructor
  · have C := group_certificate k (fun y => decide (y≤p)) (fun y => decide (y≤p)) (groups k xs)
      (fun l _ x e ex hl => by
        have a := middle_left e
        have b := count_mono l (p:=fun y => decide (y≤x)) (q:=fun y => decide (y≤p))
          (fun y hy => decide_eq_true ((of_decide_eq_true hy : y≤x).trans (of_decide_eq_true ex)))
        exact (show (k+1)/2 ≤ (l.length+1)/2 by omega).trans (a.trans b))
    rw [L] at C
    change ((k+1)/2)*countLE p (medians k xs) ≤ countLE p xs + _ at C
    exact (Nat.mul_le_mul_left _ gL).trans (C.trans (Nat.add_le_add_left hs _))
  · have C := group_certificate k (fun y => decide (p≤y)) (fun y => decide (p≤y)) (groups k xs)
      (fun l _ x e ex hl => by
        have a := middle_right e
        have b := count_mono l (p:=fun y => decide (x≤y)) (q:=fun y => decide (p≤y))
          (fun y hy => decide_eq_true ((of_decide_eq_true ex : p≤x).trans (of_decide_eq_true hy)))
        exact (show (k+1)/2 ≤ (l.length+1)/2 by omega).trans (a.trans b))
    rw [L] at C
    change ((k+1)/2)*countGE p (medians k xs) ≤ countGE p xs + _ at C
    exact (Nat.mul_le_mul_left _ gR).trans (C.trans (Nat.add_le_add_left hs _))

theorem pivot_five (xs : List α) {p : α}
    (h : IsRank (medians 5 xs) (((medians 5 xs).length-1)/2) p) :
    10*(low p xs).length ≤ 7*xs.length+30 ∧
    10*(high p xs).length ≤ 7*xs.length+30 := by
  obtain ⟨hl,hr⟩ := pivot_bound 5 (by decide) xs h
  have HL := split_length p xs
  have HR := ge_low p xs
  rw [countLT_eq] at HR
  simp only [medians_length,groups_length 5 (by decide)] at hl hr
  omega

theorem pivot_seven (xs : List α) {p : α}
    (h : IsRank (medians 7 xs) (((medians 7 xs).length-1)/2) p) :
    7*(low p xs).length ≤ 5*xs.length+28 ∧
    7*(high p xs).length ≤ 5*xs.length+28 := by
  obtain ⟨hl,hr⟩ := pivot_bound 7 (by decide) xs h
  have HL := split_length p xs
  have HR := ge_low p xs
  rw [countLT_eq] at HR
  simp only [medians_length,groups_length 7 (by decide)] at hl hr
  omega

end CLRS.OrderStats.Det
