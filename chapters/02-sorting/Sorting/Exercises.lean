import Sorting.Merge
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Chapter 2, Exercises 2.5 and 2.6. -/

namespace FunctionalDataStructures.Sorting

universe u
variable {α : Type u}

private theorem twoStep {P : List α → Prop}
    (empty : P []) (singleton : ∀ x, P [x])
    (cons_cons : ∀ x y xs, P xs → P (x :: y :: xs)) : ∀ xs, P xs
  | [] => empty
  | [x] => singleton x
  | x :: y :: xs => cons_cons x y xs (twoStep empty singleton cons_cons xs)

/-- One traversal, consing alternate elements onto the two piles. -/
def halve : List α → List α × List α → List α × List α
  | [], acc => acc
  | [x], (as, bs) => (x :: as, bs)
  | x :: y :: xs, (as, bs) => halve xs (x :: as, y :: bs)

theorem halve_lengths (xs as bs : List α) :
    (halve xs (as, bs)).1.length = as.length + (xs.length + 1) / 2 ∧
    (halve xs (as, bs)).2.length = bs.length + xs.length / 2 := by
  induction xs using twoStep generalizing as bs with
  | empty => simp [halve]
  | singleton x => simp [halve]
  | cons_cons x y xs ih =>
    rw [halve]
    have h := ih (x :: as) (y :: bs)
    simp only [List.length_cons] at h ⊢
    omega

private def bag (xs : List α) : Multiset α := xs

private theorem bag_append (xs ys : List α) : bag (xs ++ ys) = bag xs + bag ys :=
  Multiset.coe_add xs ys

private theorem bag_cons (x : α) (xs : List α) : bag (x :: xs) = {x} + bag xs := by
  simp [bag]

theorem halve_bag (xs as bs : List α) :
    bag (halve xs (as, bs)).1 + bag (halve xs (as, bs)).2 =
      bag xs + bag as + bag bs := by
  induction xs using twoStep generalizing as bs with
  | empty => simp [halve, bag]
  | singleton x => simp [halve, bag_cons, bag]
  | cons_cons x y xs ih =>
    rw [halve, ih]
    simp only [bag_cons]
    ac_rfl

section Linear
variable [LinearOrder α]

/-- Top-down merge sort with alternating, reversed piles. -/
def msort2 (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then xs
  else
    let halves := halve xs ([], [])
    merge (msort2 halves.1) (msort2 halves.2)
termination_by xs.length
decreasing_by
  all_goals
    have h := halve_lengths xs [] []
    simp only [List.length_nil, Nat.zero_add] at h
    omega

theorem msort2_bag (xs : List α) : (msort2 xs : Multiset α) = xs := by
  fun_induction msort2 xs with
  | case1 xs h => simp [msort2, h]
  | case2 xs h halves ih₁ ih₂ =>
    rw [msort2, dif_neg h]
    rw [Multiset.coe_eq_coe.mpr (merge_perm _ _), ← Multiset.coe_add, ih₁, ih₂]
    simpa [bag] using halve_bag xs [] []

theorem msort2_sorted (xs : List α) : (msort2 xs).Pairwise (· ≤ ·) := by
  fun_induction msort2 xs with
  | case1 xs h =>
    rw [msort2, dif_pos h]
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys => simp at h
  | case2 xs h halves ih₁ ih₂ =>
    rw [msort2, dif_neg h]
    exact merge_sorted ih₁ ih₂

/-- Tail-recursive pairwise merge pass. The accumulator receives runs in reverse order. -/
def mergeAdj2 (acc : List (List α)) : List (List α) → List (List α)
  | [] => acc
  | [xs] => xs :: acc
  | xs :: ys :: zss => mergeAdj2 (merge xs ys :: acc) zss

theorem mergeAdj2_length (acc xss : List (List α)) :
    (mergeAdj2 acc xss).length = acc.length + (xss.length + 1) / 2 := by
  induction xss using twoStep generalizing acc with
  | empty => simp [mergeAdj2]
  | singleton xs => simp [mergeAdj2, Nat.add_comm]
  | cons_cons xs ys zss ih =>
    rw [mergeAdj2, ih]
    simp only [List.length_cons]
    omega

private theorem mergeAdj2_bag (acc xss : List (List α)) :
    bag (mergeAdj2 acc xss).flatten = bag acc.flatten + bag xss.flatten := by
  induction xss using twoStep generalizing acc with
  | empty => simp [mergeAdj2, bag]
  | singleton xs => simp [mergeAdj2, bag_append, Nat.add_comm, add_comm]
  | cons_cons xs ys zss ih =>
    rw [mergeAdj2, ih]
    simp only [List.flatten_cons, bag_append]
    change (↑(merge xs ys) : Multiset α) + _ + _ = _
    rw [Multiset.coe_eq_coe.mpr (merge_perm xs ys)]
    change bag (xs ++ ys) + _ + _ = _
    rw [bag_append]
    ac_rfl

theorem mergeAdj2_multiset (acc xss : List (List α)) :
    ((mergeAdj2 acc xss).flatten : Multiset α) =
      (acc.flatten : Multiset α) + (xss.flatten : Multiset α) :=
  mergeAdj2_bag acc xss

/-- Comparison count of the tail-recursive pass, accumulated along the pass. -/
def CmergeAdj2 (spent : Nat) : List (List α) → Nat
  | [] => spent
  | [_] => spent
  | xs :: ys :: zss => CmergeAdj2 (spent + Cmerge xs ys) zss

theorem CmergeAdj2_eq (xss : List (List α)) (spent : Nat) :
    CmergeAdj2 spent xss = spent + CmergeAdj xss := by
  induction xss using twoStep generalizing spent with
  | empty => simp [CmergeAdj2, CmergeAdj]
  | singleton xs => simp [CmergeAdj2, CmergeAdj]
  | cons_cons xs ys zss ih =>
    rw [CmergeAdj2, CmergeAdj, ih, Nat.add_assoc]

theorem mergeAdj2_sorted (acc xss : List (List α))
    (ha : ∀ zs ∈ acc, zs.Pairwise (· ≤ ·))
    (hx : ∀ zs ∈ xss, zs.Pairwise (· ≤ ·)) :
    ∀ zs ∈ mergeAdj2 acc xss, zs.Pairwise (· ≤ ·) := by
  induction xss using twoStep generalizing acc with
  | empty => exact ha
  | singleton xs =>
    intro zs hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx zs (by simp)
    · exact ha zs hz
  | cons_cons xs ys zss ih =>
    rw [mergeAdj2]
    apply ih
    · intro zs hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact merge_sorted (hx xs (by simp)) (hx ys (by simp))
      · exact ha zs hz
    · exact fun zs hz => hx zs (by simp [hz])

def mergeAll2 : List (List α) → List α
  | [] => []
  | [xs] => xs
  | xs :: ys :: zss => mergeAll2 (mergeAdj2 [] (xs :: ys :: zss))
termination_by xss => xss.length
decreasing_by rw [mergeAdj2_length]; simp only [List.length_nil, List.length_cons, Nat.zero_add]; omega

theorem mergeAll2_bag (xss : List (List α)) :
    (mergeAll2 xss : Multiset α) = (xss.flatten : Multiset α) := by
  fun_induction mergeAll2 xss with
  | case1 => simp [mergeAll2]
  | case2 xs => simp [mergeAll2]
  | case3 xs ys zss ih =>
    rw [mergeAll2, ih]
    simpa [bag] using mergeAdj2_bag ([] : List (List α)) (xs :: ys :: zss)

theorem mergeAll2_sorted (xss : List (List α)) (h : ∀ zs ∈ xss, zs.Pairwise (· ≤ ·)) :
    (mergeAll2 xss).Pairwise (· ≤ ·) := by
  fun_induction mergeAll2 xss with
  | case1 => simp [mergeAll2]
  | case2 xs => simpa [mergeAll2] using h xs (by simp)
  | case3 xs ys zss ih =>
    rw [mergeAll2]
    exact ih (mergeAdj2_sorted [] _ (by simp) h)

def msortBU2 (xs : List α) : List α := mergeAll2 (xs.map fun x => [x])

omit [LinearOrder α] in
private theorem flatten_singletons (xs : List α) : (xs.map fun x => [x]).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem msortBU2_bag (xs : List α) : (msortBU2 xs : Multiset α) = xs := by
  rw [msortBU2, mergeAll2_bag, flatten_singletons]

theorem msortBU2_sorted (xs : List α) : (msortBU2 xs).Pairwise (· ≤ ·) := by
  refine mergeAll2_sorted _ ?_
  intro zs hz
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
  simp

end Linear
end FunctionalDataStructures.Sorting
