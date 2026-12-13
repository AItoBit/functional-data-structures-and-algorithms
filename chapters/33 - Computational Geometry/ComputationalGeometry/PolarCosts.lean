import ComputationalGeometry.CollinearTriples
import Mathlib.Data.Nat.Log

namespace CLRS.ComputationalGeometry

namespace ComparatorCost

variable {α : Type}

/-- Merge with a count of the calls to the comparator. -/
def merge (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | a::xs,b::ys =>
    if le a b then
      let tail := merge le xs (b::ys)
      (a::tail.1,tail.2+1)
    else
      let tail := merge le (a::xs) ys
      (b::tail.1,tail.2+1)

theorem merge_result (le : α → α → Bool) (x y : List α) :
    (merge le x y).1 = List.merge x y le := by
  cases x with
  | nil => simp [merge]
  | cons a xs =>
    cases y with
    | nil => simp [merge]
    | cons b ys =>
      by_cases h : le a b
      · simp [merge,List.merge,h,merge_result le xs (b::ys)]
      · simp [merge,List.merge,h,merge_result le (a::xs) ys]
termination_by x.length+y.length
decreasing_by all_goals simp

theorem merge_bound (le : α → α → Bool) (x y : List α) :
    (merge le x y).2 ≤ x.length + y.length := by
  cases x with
  | nil => simp [merge]
  | cons a xs =>
    cases y with
    | nil => simp [merge]
    | cons b ys =>
      by_cases h : le a b
      · have cost := merge_bound le xs (b::ys)
        simp only [merge,h,if_true,List.length_cons] at cost ⊢
        omega
      · have cost := merge_bound le (a::xs) ys
        simp only [merge,h,Bool.false_eq_true,if_false,List.length_cons] at cost ⊢
        omega
termination_by x.length+y.length
decreasing_by all_goals simp

open List.MergeSort.Internal in
def sort (le : α → α → Bool) : (xs : List α) → List α × ℕ
  | [] => ([],0)
  | [a] => ([a],0)
  | a::b::xs =>
    let lr := splitInTwo ⟨a::b::xs,rfl⟩
    have := by simpa using lr.1.2
    have := by simpa using lr.2.2
    let l := sort le lr.1
    let r := sort le lr.2
    let z := merge le l.1 r.1
    (z.1,z.2 + l.2 + r.2)
termination_by xs => xs.length

open List.MergeSort.Internal in
theorem sort_result (le : α → α → Bool) (xs : List α) :
    (sort le xs).1 = xs.mergeSort le := by
  cases xs with
  | nil => simp [sort]
  | cons a xs =>
    cases xs with
    | nil => simp [sort]
    | cons b xs =>
      let lr := splitInTwo ⟨a::b::xs,rfl⟩
      have := by simpa using lr.1.2
      have := by simpa using lr.2.2
      rw [sort,List.mergeSort]
      change (merge le (sort le lr.1).1 (sort le lr.2).1).1 =
        List.merge (lr.1.val.mergeSort le) (lr.2.val.mergeSort le) le
      rw [merge_result, sort_result le lr.1, sort_result le lr.2]
termination_by xs.length
decreasing_by all_goals simp <;> omega

open List.MergeSort.Internal in
theorem sort_bound (le : α → α → Bool) (d : ℕ) (xs : List α)
    (bound : xs.length ≤ 2^d) : (sort le xs).2 ≤ xs.length*d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons a xs =>
      cases xs with
      | nil => simp [sort]
      | cons b xs => simp at bound
  | succ d ih =>
    cases xs with
    | nil => simp [sort]
    | cons a xs =>
      cases xs with
      | nil => simp [sort]
      | cons b xs =>
        let l := a::b::xs
        let lr := splitInTwo ⟨l,rfl⟩
        have l1 : lr.1.val.length = (l.length+1)/2 := lr.1.2
        have l2 : lr.2.val.length = l.length/2 := lr.2.2
        have scale : l.length ≤ 2^d*2 := by simpa [pow_succ,l] using bound
        have left := ih lr.1 (by rw [l1]; omega)
        have right := ih lr.2 (by rw [l2]; omega)
        have both : (sort le lr.1).2 + (sort le lr.2).2 ≤ l.length*d := by
          have sum : lr.1.val.length+lr.2.val.length = l.length := by omega
          exact (Nat.add_le_add left right).trans (by rw [← Nat.add_mul,sum])
        rw [sort]
        change (merge le (sort le lr.1).1 (sort le lr.2).1).2 + (sort le lr.1).2 +
          (sort le lr.2).2 ≤ l.length*(d+1)
        have z' : (merge le (sort le lr.1).1 (sort le lr.2).1).2 ≤ l.length := by
          exact (merge_bound le _ _).trans (by
            rw [sort_result,sort_result,List.length_mergeSort,List.length_mergeSort,l1,l2]
            omega)
        rw [Nat.add_assoc,Nat.mul_succ,Nat.add_comm (l.length*d) l.length]
        exact Nat.add_le_add z' both

end ComparatorCost

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def polarSortWitness (o : Point K) (points : List (Point K)) : List (Point K) × ℕ :=
  ComparatorCost.sort (fun p q => decide (polarLE (centered o p) (centered o q))) points

theorem polarSortWitness_result (o : Point K) (points : List (Point K)) :
    (polarSortWitness o points).1 = polarSort o points := ComparatorCost.sort_result _ _

theorem polarSortWitness_bound (o : Point K) (points : List (Point K)) :
    (polarSortWitness o points).2 ≤ points.length*Nat.clog 2 points.length := by
  exact ComparatorCost.sort_bound _ _ _ (Nat.le_pow_clog (by decide) _)

/-- The scan uses at most one comparison per list entry. -/
def adjacentTieTests (o : Point K) : List (Point K) → ℕ
  | p::q::pts => if lineRayLE o q p then 1 else 1+adjacentTieTests o (q::pts)
  | _ => 0

theorem adjacentTieTests_bound (o : Point K) (vertices : List (Point K)) :
    adjacentTieTests o vertices ≤ vertices.length := by
  induction vertices with
  | nil => simp [adjacentTieTests]
  | cons p rest ih =>
    cases rest with
    | nil => simp [adjacentTieTests]
    | cons q tail =>
      simp only [adjacentTieTests,List.length_cons] at ih ⊢
      split <;> omega

/-- Count comparisons in one anchor's undirected angle sort and adjacent scan. -/
def collinearWithCost (points : List (Point K)) (o : Point K) : ℕ :=
  let sorted := ComparatorCost.sort
    (fun p q => decide (lineRayLE o p q)) (points.filter fun p => decide (p ≠ o))
  sorted.2 + adjacentTieTests o sorted.1

theorem collinearWithCost_bound (points : List (Point K)) (o : Point K) :
    collinearWithCost points o ≤ points.length*(Nat.clog 2 points.length+1) := by
  let ps := points.filter fun p => decide (p ≠ o)
  let d := Nat.clog 2 points.length
  let le := fun (p q : Point K) => decide (lineRayLE o p q)
  have pl : ps.length ≤ points.length := List.length_filter_le _ _
  have bound : points.length ≤ 2^d := Nat.le_pow_clog (by decide) _
  have s := (ComparatorCost.sort_bound le d ps (pl.trans bound)).trans (Nat.mul_le_mul_right d pl)
  have t := adjacentTieTests_bound o (ComparatorCost.sort le ps).1
  have lens : (ComparatorCost.sort le ps).1.length = ps.length := by
    rw [ComparatorCost.sort_result,List.length_mergeSort]
  rw [lens] at t
  change (ComparatorCost.sort le ps).2 + adjacentTieTests o (ComparatorCost.sort le ps).1 ≤
    points.length*(d+1)
  rw [Nat.mul_succ]
  exact Nat.add_le_add s (t.trans pl)

/-- Summing all anchors upper-bounds the short-circuit search. -/
def collinearTripleCost (points : List (Point K)) : ℕ :=
  (points.map (collinearWithCost points)).sum

theorem collinearTripleCost_bound (points : List (Point K)) :
    collinearTripleCost points ≤ points.length^2*(Nat.clog 2 points.length+1) := by
  let b := points.length*(Nat.clog 2 points.length+1)
  have h (anchors : List (Point K)) :
      (anchors.map (collinearWithCost points)).sum ≤ anchors.length*b := by
    induction anchors with
    | nil => simp
    | cons o rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add (collinearWithCost_bound points o) ih).trans (by rw [Nat.add_comm])
  exact (h points).trans (by simp [pow_two,b,Nat.mul_assoc])

end CLRS.ComputationalGeometry
