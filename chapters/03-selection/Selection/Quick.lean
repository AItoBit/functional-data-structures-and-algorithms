import Selection.Spec

/-!
## 3.1 · Quickselect

A first-element pivot makes both strict partitions shorter than the input.
Only one partition is searched. The abstract recurrence in the specification
also permits a pivot outside the list, but such a choice can prevent progress.
-/

namespace FunctionalDataStructures.Selection

variable {α : Type*} [LinearOrder α]

/-- Selection with the first element as the pivot at each recursive call. -/
def quickselect (k : Nat) (xs : List α) : Option α :=
  match xs with
  | [] => none
  | p :: rest =>
    let ls := lower p (p :: rest)
    let es := equal p (p :: rest)
    let gs := upper p (p :: rest)
    if k < ls.length then quickselect k ls
    else if k < ls.length + es.length then some p
    else quickselect (k - ls.length - es.length) gs
termination_by xs.length
decreasing_by
  · exact lower_length_lt (by simp)
  · exact upper_length_lt (by simp)

theorem quickselect_eq_select (k : Nat) (xs : List α) :
    quickselect k xs = select k xs := by
  fun_induction quickselect k xs with
  | case1 k => simp [quickselect, select, sortValues]
  | case2 k p rest ls h ih =>
    rw [quickselect, select_partition_all p]
    change (if k < ls.length then _ else _) = (if k < ls.length then _ else _)
    simpa only [if_pos h] using ih
  | case3 k p rest ls es hl he =>
    rw [quickselect, select_partition_all p]
    change (if k < ls.length then _ else if k < ls.length + es.length then _ else _) =
      (if k < ls.length then _ else if k < ls.length + es.length then _ else _)
    simp only [if_neg hl, if_pos he]
  | case4 k p rest ls es gs hl he ih =>
    rw [quickselect, select_partition_all p]
    change (if k < ls.length then _ else if k < ls.length + es.length then _ else _) =
      (if k < ls.length then _ else if k < ls.length + es.length then _ else _)
    simpa only [if_neg hl, if_neg he] using ih

theorem quickselect_rank {k : Nat} {xs : List α} {a : α} :
    quickselect k xs = some a ↔ HasRank a k xs := by
  rw [quickselect_eq_select, select_eq_some_iff_rank]

theorem quickselect_eq_none {k : Nat} {xs : List α} :
    quickselect k xs = none ↔ xs.length ≤ k := by
  rw [quickselect_eq_select, select_eq_none_iff]

end FunctionalDataStructures.Selection
