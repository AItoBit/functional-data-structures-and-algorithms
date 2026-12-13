import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Induction

/-! CLRS §2.1–2.2: stable insertion, its prefix invariant and exact RAM count. -/

namespace CLRS.GettingStarted

universe u v
variable {α : Type u} {κ : Type v}

section Keyed
variable [LinearOrder κ] (key : α → κ)

/-- Insert a new item after all existing items of equal key. -/
def insertKey (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x < key y then x :: y :: ys else y :: insertKey x ys

theorem insertKey_perm (x : α) (xs : List α) :
    (insertKey key x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insertKey]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem insertKey_sorted (x : α) (xs : List α)
    (hs : xs.Pairwise (fun a b => key a ≤ key b)) :
    (insertKey key x xs).Pairwise (fun a b => key a ≤ key b) := by
  induction xs with
  | nil => simp [insertKey]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp hs
    rw [insertKey]
    split
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.le
      · exact le_trans h.le (hy.1 z hz)
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_, ih hy.2⟩
      intro z hz
      rcases List.mem_cons.mp ((insertKey_perm key x ys).mem_iff.mp hz) with rfl | hz
      · exact le_of_not_gt h
      · exact hy.1 z hz

/-- Each iteration appends one item to the processed prefix of the input. -/
def insertionSortKey (xs : List α) : List α :=
  xs.foldl (fun done x => insertKey key x done) []

theorem insertionFold_perm (xs done : List α) :
    (xs.foldl (fun acc x => insertKey key x acc) done).Perm (done ++ xs) := by
  induction xs generalizing done with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (((insertKey_perm key x done).append_right xs).trans
      (List.perm_middle (a := x) (l₁ := done) (l₂ := xs)).symm)

theorem insertionFold_sorted (xs done : List α)
    (hs : done.Pairwise (fun a b => key a ≤ key b)) :
    (xs.foldl (fun acc x => insertKey key x acc) done).Pairwise (fun a b => key a ≤ key b) := by
  induction xs generalizing done with
  | nil => exact hs
  | cons x xs ih => exact ih _ (insertKey_sorted key x done hs)

theorem insertionSortKey_perm (xs : List α) : (insertionSortKey key xs).Perm xs :=
  insertionFold_perm key xs []

theorem insertionSortKey_sorted (xs : List α) :
    (insertionSortKey key xs).Pairwise (fun a b => key a ≤ key b) :=
  insertionFold_sorted key xs [] List.Pairwise.nil

/-- At the start of the next pass the processed prefix is a sorted permutation
of the original prefix, and the unprocessed suffix remains in input order. -/
def insertionState (xs : List α) (passes : Nat) : List α × List α :=
  (insertionSortKey key (xs.take passes), xs.drop passes)

theorem insertionState_invariant (xs : List α) (passes : Nat) :
    (insertionState key xs passes).1.Pairwise (fun a b => key a ≤ key b) ∧
      (insertionState key xs passes).1.Perm (xs.take passes) ∧
      (insertionState key xs passes).2 = xs.drop passes :=
  ⟨insertionSortKey_sorted key _, insertionSortKey_perm key _, rfl⟩

theorem insertionSortKey_append_singleton (xs : List α) (x : α) :
    insertionSortKey key (xs ++ [x]) = insertKey key x (insertionSortKey key xs) := by
  simp [insertionSortKey, List.foldl_append]

theorem insertionState_initial (xs : List α) : insertionState key xs 0 = ([], xs) := by
  simp [insertionState, insertionSortKey]

theorem insertionState_step (xs : List α) (i : Nat) (hi : i < xs.length) :
    insertionState key xs (i + 1) =
      (insertKey key xs[i] (insertionState key xs i).1, (insertionState key xs i).2.tail) := by
  unfold insertionState
  rw [List.take_succ_eq_append_getElem hi, insertionSortKey_append_singleton]
  simp [List.tail_drop]

theorem insertionState_final (xs : List α) :
    insertionState key xs xs.length = (insertionSortKey key xs, []) := by
  simp [insertionState]

private theorem filter_insertKey (x : α) (ys : List α) (k : κ)
    (hs : ys.Pairwise (fun a b => key a ≤ key b)) :
    (insertKey key x ys).filter (fun a => decide (key a = k)) =
      ys.filter (fun a => decide (key a = k)) ++ (if key x = k then [x] else []) := by
  induction ys with
  | nil => by_cases h : key x = k <;> simp [insertKey, h]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp hs
    by_cases hlt : key x < key y
    · rw [insertKey, if_pos hlt]
      by_cases hx : key x = k
      · have hz : (y :: ys).filter (fun a => decide (key a = k)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro z hz hz'
          have he : key z = k := of_decide_eq_true hz'
          rcases List.mem_cons.mp hz with rfl | hz
          · exact (ne_of_lt hlt) (hx.trans he.symm)
          · exact (ne_of_lt (lt_of_lt_of_le hlt (hy.1 z hz))) (hx.trans he.symm)
        simp [hx, hz]
      · simp [hx]
    · rw [insertKey, if_neg hlt]
      by_cases h : key y = k <;> simp [List.filter_cons, h, ih hy.2]

private theorem filter_insertionFold (xs done : List α) (k : κ)
    (hs : done.Pairwise (fun a b => key a ≤ key b)) :
    (xs.foldl (fun acc x => insertKey key x acc) done).filter (fun a => decide (key a = k)) =
      done.filter (fun a => decide (key a = k)) ++ xs.filter (fun a => decide (key a = k)) := by
  induction xs generalizing done with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (insertKey_sorted key x done hs), filter_insertKey key x done k hs]
    by_cases h : key x = k <;> simp [h, List.append_assoc]

/-- Every equal-key subsequence retains its input order. -/
theorem insertionSortKey_stable (xs : List α) (k : κ) :
    (insertionSortKey key xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) := by
  simpa only [insertionSortKey, List.filter_nil, List.nil_append] using
    filter_insertionFold key xs [] k List.Pairwise.nil

/-- Shift count of the array pass: it moves exactly the suffix with strictly
larger keys in the sorted prefix. -/
def shiftCountKey (x : α) (done : List α) : Nat :=
  (done.filter (fun y => decide (key x < key y))).length

def countedInsertionKey (xs : List α) : List α × Nat :=
  xs.foldl (fun state x => (insertKey key x state.1, state.2 + shiftCountKey key x state.1)) ([], 0)

def insertionShiftCount (xs : List α) : Nat := (countedInsertionKey key xs).2

private theorem countedFold_fst (xs : List α) (state : List α × Nat) :
    (xs.foldl (fun st x => (insertKey key x st.1, st.2 + shiftCountKey key x st.1)) state).1 =
      xs.foldl (fun acc x => insertKey key x acc) state.1 := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem countedInsertionKey_fst (xs : List α) :
    (countedInsertionKey key xs).1 = insertionSortKey key xs := countedFold_fst key xs _

theorem insertionShiftCount_append_singleton (xs : List α) (x : α) :
    insertionShiftCount key (xs ++ [x]) =
      insertionShiftCount key xs + (xs.filter (fun y => decide (key x < key y))).length := by
  unfold insertionShiftCount
  rw [show countedInsertionKey key (xs ++ [x]) =
      (insertKey key x (countedInsertionKey key xs).1,
        (countedInsertionKey key xs).2 + shiftCountKey key x (countedInsertionKey key xs).1) by
        simp [countedInsertionKey, List.foldl_append]]
  simp only [countedInsertionKey_fst, shiftCountKey]
  rw [((insertionSortKey_perm key xs).filter _).length_eq]

theorem insertionShiftCount_le (xs : List α) :
    2 * insertionShiftCount key xs ≤ xs.length * (xs.length - 1) := by
  induction xs using List.reverseRecOn with
  | nil => simp [insertionShiftCount, countedInsertionKey]
  | append_singleton xs x ih =>
    rw [insertionShiftCount_append_singleton, List.length_append, List.length_singleton]
    have hf := List.length_filter_le (fun y => decide (key x < key y)) xs
    cases hlen : xs.length with
    | zero =>
      have hn := List.length_eq_zero_iff.mp hlen
      subst xs
      simp [insertionShiftCount, countedInsertionKey]
    | succ n =>
      simp only [hlen, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul,
        Nat.mul_one, Nat.one_mul] at ih ⊢
      omega

theorem insertionShiftCount_sorted (xs : List α)
    (hs : xs.Pairwise (fun a b => key a ≤ key b)) : insertionShiftCount key xs = 0 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hp := List.pairwise_append.mp hs
    rw [insertionShiftCount_append_singleton, ih hp.1]
    have hzero : (xs.filter (fun y => decide (key x < key y))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy hb
      exact (not_lt_of_ge (hp.2.2 y hy x (by simp))) (of_decide_eq_true hb)
    simp [hzero]

theorem insertionShiftCount_reverse (xs : List α)
    (hs : xs.Pairwise (fun a b => key b < key a)) :
    2 * insertionShiftCount key xs = xs.length * (xs.length - 1) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hp := List.pairwise_append.mp hs
    have hall : (xs.filter (fun y => decide (key x < key y))) = xs := by
      apply List.filter_eq_self.mpr
      intro y hy
      exact decide_eq_true (hp.2.2 y hy x (by simp))
    rw [insertionShiftCount_append_singleton, hall, List.length_append, List.length_singleton]
    have hi := ih hp.1
    cases hlen : xs.length with
    | zero => simp [hlen] at hi ⊢; omega
    | succ n =>
      simp only [hlen, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul,
        Nat.mul_one, Nat.one_mul] at hi ⊢
      omega


/-- Shift strictly larger entries while scanning the reversed sorted prefix.
The result is stored in this same right-to-left orientation. -/
def shiftBackward (x : α) : List α → List α × Nat
  | [] => ([x], 0)
  | y :: ys =>
    if key x < key y then
      let result := shiftBackward x ys
      (y :: result.1, result.2 + 1)
    else (x :: y :: ys, 0)

/-- Expose the result in normal left-to-right order and report its move count. -/
def backwardInsertionPass (x : α) (done : List α) : List α × Nat :=
  let result := shiftBackward key x done.reverse
  (result.1.reverse, result.2)

private theorem insertKey_append_greater (x y : α) (xs : List α) (h : key x < key y) :
    insertKey key x (xs ++ [y]) = insertKey key x xs ++ [y] := by
  induction xs with
  | nil => simp [insertKey, h]
  | cons z zs ih =>
    simp only [List.cons_append, insertKey]
    split <;> simp [ih]

private theorem insertKey_at_end (x : α) (xs : List α) (h : ∀ a ∈ xs, key a ≤ key x) :
    insertKey key x xs = xs ++ [x] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [insertKey, if_neg (not_lt_of_ge (h a (by simp))), List.cons_append]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- The actual right-to-left shift loop agrees with the stable list specification,
and shifts precisely the greater elements of the processed prefix. -/
theorem backwardInsertionPass_correct (x : α) (done : List α)
    (hs : done.Pairwise (fun a b => key a ≤ key b)) :
    backwardInsertionPass key x done = (insertKey key x done, shiftCountKey key x done) := by
  induction done using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    have hp := List.pairwise_append.mp hs
    have hback := ih hp.1
    unfold backwardInsertionPass at hback ⊢
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, shiftBackward]
    by_cases hxy : key x < key y
    · rw [if_pos hxy, insertKey_append_greater key x y ys hxy]
      simp only [List.reverse_cons, Prod.mk.injEq]
      have h := Prod.mk.inj hback
      refine ⟨congrArg (fun zs : List α => zs ++ [y]) h.1, ?_⟩
      simp only [shiftCountKey, List.filter_append, List.filter_cons, List.filter_nil,
        hxy, decide_true, if_true, List.length_append, List.length_singleton] at h ⊢
      omega
    · rw [if_neg hxy]
      have hle : ∀ z ∈ ys ++ [y], key z ≤ key x := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact (hp.2.2 z hz y (by simp)).trans (le_of_not_gt hxy)
        · have hz' : z = y := by simpa using hz
          subst z
          exact le_of_not_gt hxy
      rw [insertKey_at_end key x _ hle]
      have hz : ((ys ++ [y]).filter (fun z => decide (key x < key z))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun z hm ht => (not_lt_of_ge (hle z hm)) (of_decide_eq_true ht)
      simp [List.reverse_cons, List.append_assoc, shiftCountKey, hz]

/-- The executable outer loop runs the backward insertion pass on each key. -/
def countedBackwardInsertion (xs : List α) : List α × Nat :=
  xs.foldl (fun state x =>
    let step := backwardInsertionPass key x state.1
    (step.1, state.2 + step.2)) ([], 0)

private theorem countedBackwardFold_correct (xs : List α) (state : List α × Nat)
    (hs : state.1.Pairwise (fun a b => key a ≤ key b)) :
    xs.foldl (fun state x =>
      let step := backwardInsertionPass key x state.1
      (step.1, state.2 + step.2)) state =
    xs.foldl (fun state x =>
      (insertKey key x state.1, state.2 + shiftCountKey key x state.1)) state := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, backwardInsertionPass_correct key x state.1 hs]
    exact ih _ (insertKey_sorted key x state.1 hs)

theorem countedBackwardInsertion_correct (xs : List α) :
    countedBackwardInsertion key xs = countedInsertionKey key xs :=
  countedBackwardFold_correct key xs ([], 0) List.Pairwise.nil

end Keyed

section Plain
variable [LinearOrder α]

abbrev insertionSort : List α → List α := insertionSortKey (id : α → α)

theorem insertionSort_perm (xs : List α) : (insertionSort xs).Perm xs :=
  insertionSortKey_perm id xs

theorem insertionSort_sorted (xs : List α) : (insertionSort xs).Pairwise (· ≤ ·) :=
  insertionSortKey_sorted id xs

/-- Exercise 2.1-2, with the same stable insertion procedure on the dual order. -/
def insertionSortDescending (xs : List α) : List α :=
  @insertionSortKey α αᵒᵈ _ id xs

theorem insertionSortDescending_perm (xs : List α) :
    (insertionSortDescending xs).Perm xs := @insertionSortKey_perm α αᵒᵈ _ id xs

theorem insertionSortDescending_sorted (xs : List α) :
    (insertionSortDescending xs).Pairwise (· ≥ ·) :=
  @insertionSortKey_sorted α αᵒᵈ _ id xs

/-- Exercise 2.3-4: solve the prefix recursively, then insert the final item. -/
def insertionSortRecursive (xs : List α) : List α :=
  match _h : xs.reverse with
  | [] => []
  | x :: revPrefix => insertKey id x (insertionSortRecursive revPrefix.reverse)
termination_by xs.length
decreasing_by
  have hh := congrArg List.length _h
  simp only [List.length_reverse, List.length_cons] at hh ⊢
  omega

theorem insertionSortRecursive_eq (xs : List α) : insertionSortRecursive xs = insertionSort xs := by
  induction xs using List.reverseRecOn with
  | nil => rw [insertionSortRecursive]; rfl
  | append_singleton xs x ih =>
    rw [insertionSortRecursive, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.reverse_reverse]
    rw [ih]
    exact (insertionSortKey_append_singleton id xs x).symm

end Plain

/-- Exercise 2.1-1: the processed prefix after each of the five nontrivial passes. -/
example : ([2, 3, 4, 5, 6] : List Nat).map (fun i =>
    (insertionState id [31, 41, 59, 26, 41, 58] i).1) =
    [[31, 41], [31, 41, 59], [26, 31, 41, 59], [26, 31, 41, 41, 59],
      [26, 31, 41, 41, 58, 59]] := by decide

end CLRS.GettingStarted
