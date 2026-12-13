import Selection.Spec

/-!
# Selection exercises 3.1–3.5

The fixed-rank algorithm retains just the lowest `k+1` values during one
tail-recursive traversal. It counts multiplicities, including tied values.
-/

namespace FunctionalDataStructures.Selection

variable {α : Type*} [LinearOrder α]

/-- Insert in order and retain only the given number of values. -/
def insertPrefix : Nat → α → List α → List α
  | 0, _, _ => []
  | _ + 1, x, [] => [x]
  | m + 1, x, y :: ys =>
      if x ≤ y then x :: (y :: ys).take m else y :: insertPrefix m x ys

private def insertFull (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertFull x ys

private theorem insertFull_perm (x : α) (ys : List α) : (insertFull x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insertFull]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (.swap x y ys)

private theorem insertFull_sorted (x : α) (ys : List α) (h : ys.Pairwise (· ≤ ·)) :
    (insertFull x ys).Pairwise (· ≤ ·) := by
  induction ys with
  | nil => simp [insertFull]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp h
    rw [insertFull]
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact le_trans hxy (hy.1 z hz)
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hy.2⟩
      intro z hz
      have hz' := (insertFull_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact le_of_lt (lt_of_not_ge hxy)
      · exact hy.1 z hz'

private theorem insertPrefix_take (m : Nat) (x : α) (ys : List α) :
    insertPrefix m x (ys.take m) = (insertFull x ys).take m := by
  induction m generalizing ys with
  | zero => rfl
  | succ m ih =>
    cases ys with
    | nil => simp [insertPrefix, insertFull]
    | cons y ys =>
      simp only [List.take_succ_cons, insertPrefix, insertFull]
      by_cases h : x ≤ y
      · simp only [h, if_true, List.take_succ_cons]
        cases m with
        | zero => rfl
        | succ m => simp [List.take_take]
      · simp [h, ih]

/-- Scan the input once, using the bounded sorted prefix as the accumulator. -/
def scanPrefix (m : Nat) : List α → List α → List α
  | [], buf => buf
  | x :: xs, buf => scanPrefix m xs (insertPrefix m x buf)

private def scanFull : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => scanFull xs (insertFull x ys)

private theorem scanPrefix_take (m : Nat) (xs ys : List α) :
    scanPrefix m xs (ys.take m) = (scanFull xs ys).take m := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp only [scanPrefix, scanFull, insertPrefix_take, ih]

private theorem scanFull_perm (xs ys : List α) : (scanFull xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    change (scanFull xs (insertFull x ys)).Perm (x :: (xs ++ ys))
    exact (ih _).trans (((insertFull_perm x ys).append_left xs).trans List.perm_middle)

private theorem scanFull_sorted (xs ys : List α) (h : ys.Pairwise (· ≤ ·)) :
    (scanFull xs ys).Pairwise (· ≤ ·) := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs ih => exact ih _ (insertFull_sorted x ys h)

def selectFixed (k : Nat) (xs : List α) : Option α := (scanPrefix (k + 1) xs [])[k]?

theorem selectFixed_correct (k : Nat) (xs : List α) : selectFixed k xs = select k xs := by
  have hp : (scanFull xs []).Perm xs := by simpa using scanFull_perm xs []
  have hs : (scanFull xs []).Pairwise (· ≤ ·) := scanFull_sorted xs [] .nil
  have ht := scanPrefix_take (k + 1) xs []
  simp only [List.take_nil] at ht
  rw [selectFixed, ht, select_of_sorted_perm k hp hs]
  simp [List.getElem?_take]

/-- The minimum-only variant retains a single value. -/
def select0 (xs : List α) : Option α := (scanPrefix 1 xs []).head?

/-- The second-smallest variant retains at most two values. -/
def select1 (xs : List α) : Option α := (scanPrefix 2 xs [])[1]?

theorem select0_correct (xs : List α) : select0 xs = select 0 xs := by
  rw [← selectFixed_correct]
  simp only [select0, selectFixed, List.head?_eq_getElem?]

theorem select1_eq_selectFixed (xs : List α) : select1 xs = selectFixed 1 xs := rfl

theorem select1_correct (xs : List α) : select1 xs = select 1 xs :=
  (select1_eq_selectFixed xs).trans (selectFixed_correct 1 xs)

private def insertPrefixTime : Nat → α → List α → Nat
  | 0, _, _ => 1
  | _ + 1, _, [] => 1
  | m + 1, x, y :: ys =>
      1 + (if x ≤ y then min m (ys.length + 1) + 1 else insertPrefixTime m x ys)

private theorem insertPrefixTime_le (m : Nat) (x : α) (ys : List α) :
    insertPrefixTime m x ys ≤ m + 2 := by
  induction m generalizing ys with
  | zero => simp [insertPrefixTime]
  | succ m ih =>
    cases ys with
    | nil => simp [insertPrefixTime]
    | cons y ys =>
      rw [insertPrefixTime]
      split
      · have hb := min_le_left m (ys.length + 1)
        omega
      · have hb := ih ys
        omega

/-- Count a scan call and each bounded insertion, including the prefix copy. -/
def scanPrefixTime (m : Nat) : List α → List α → Nat
  | [], _ => 1
  | x :: xs, ys =>
      1 + insertPrefixTime m x ys + scanPrefixTime m xs (insertPrefix m x ys)

private theorem scanPrefixTime_le (m : Nat) (xs ys : List α) :
    scanPrefixTime m xs ys ≤ (m + 3) * xs.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [scanPrefixTime]
  | cons x xs ih =>
    have h := ih (insertPrefix m x ys)
    have h' := insertPrefixTime_le m x ys
    simp only [scanPrefixTime, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Add one call per final index step, including the final lookup. -/
def TselectFixed (k : Nat) (xs : List α) : Nat := scanPrefixTime (k + 1) xs [] + k + 1

theorem TselectFixed_le (k : Nat) (xs : List α) :
    TselectFixed k xs ≤ k * xs.length + 4 * xs.length + k + 2 := by
  have h := scanPrefixTime_le (k + 1) xs ([] : List α)
  simp only [TselectFixed, Nat.add_mul] at h ⊢
  omega


private theorem filter_length_set_add_one {β : Type*} (p : β → Bool)
    (xs : List β) (i : Nat) (hi : i < xs.length) (z : β)
    (hx : ¬ p xs[i]) (hz : p z) :
    ((xs.set i z).filter p).length = (xs.filter p).length + 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      change ¬p x = true at hx
      simp [List.filter_cons, hx, hz]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hh := ih i hi' (by simpa using hx)
      by_cases hp : p x <;> simp [List.filter_cons, hp, hh, Nat.add_comm]

private theorem equal_length_nodup {xs : List α} {y : α}
    (hd : xs.Nodup) (hm : y ∈ xs) : (equal y xs).length = 1 := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    have hd' := List.nodup_cons.mp hd
    by_cases h : x = y
    · subst x
      have hempty : equal y xs = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz hzy =>
          hd'.1 ((of_decide_eq_true hzy : z = y) ▸ hz))
      simp [equal, List.filter_cons, show xs.filter (fun z => decide (z = y)) = [] from hempty]
    · have htail : y ∈ xs := by simpa [Ne.symm h] using hm
      have hlen := ih hd'.2 htail
      simpa [equal, List.filter_cons, h] using hlen

/-- Exercise 3.4: each position can change the selected value on distinct integers. -/
theorem select_sensitive_to_each_position (xs : List Int) (k i : Nat)
    (hk : k < xs.length) (hi : i < xs.length) (hd : xs.Nodup) :
    ∃ z : Int, select k (xs.set i z) ≠ select k xs := by
  obtain ⟨y, hy⟩ := select_some_of_lt hk
  have he := equal_length_nodup hd (select_mem hy)
  have hsum := partition_lengths y xs
  have hcount := select_rank hy
  have hLow : (lower y xs).length = k := by omega
  have hHigh : (upper y xs).length = xs.length - k - 1 := by omega
  by_cases hiy : xs[i] < y
  · have ht : (upper y (xs.set i (y + 1))).length = (upper y xs).length + 1 := by
      exact filter_length_set_add_one (fun z => decide (y < z)) xs i hi (y + 1)
        (by simpa using not_lt_of_ge (le_of_lt hiy)) (by simp)
    refine ⟨y + 1, fun h => ?_⟩
    rw [hy] at h
    have hh := (select_rank h).2
    rw [List.length_set, ht, hHigh] at hh
    omega
  · have ht : (lower y (xs.set i (y - 1))).length = (lower y xs).length + 1 := by
      exact filter_length_set_add_one (fun z => decide (z < y)) xs i hi (y - 1)
        (by simpa using hiy) (by simp only [decide_eq_true_eq]; omega)
    refine ⟨y - 1, fun h => ?_⟩
    rw [hy] at h
    have hh := (select_rank h).1
    rw [ht, hLow] at hh
    omega

/-- Compute lower and upper bounds in a single pass over the remaining input. -/
private def scanExtrema : List α → α → α → α × α
  | [], lo, hi => (lo, hi)
  | x :: xs, lo, hi => scanExtrema xs (min lo x) (max hi x)

private theorem scanExtrema_bounds (xs : List α) (lo hi : α) :
    (scanExtrema xs lo hi).1 ≤ lo ∧ hi ≤ (scanExtrema xs lo hi).2 ∧
    ∀ x ∈ xs, (scanExtrema xs lo hi).1 ≤ x ∧ x ≤ (scanExtrema xs lo hi).2 := by
  induction xs generalizing lo hi with
  | nil => simp [scanExtrema]
  | cons x xs ih =>
    have h := ih (min lo x) (max hi x)
    refine ⟨le_trans h.1 (min_le_left _ _), le_trans (le_max_left _ _) h.2.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨le_trans h.1 (min_le_right _ _), le_trans (le_max_right _ _) h.2.1⟩
    · exact h.2.2 y hy

/-- Pad with extreme values so the requested rank becomes the lower median. -/
def reduceSelectMedian (k : Nat) (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: rest =>
    let n := xs.length
    let bounds := scanExtrema rest x x
    if n - 1 ≤ 2 * k then
      xs ++ List.replicate (2 * k + 1 - n) bounds.2
    else
      List.replicate (n - 1 - 2 * k) bounds.1 ++ xs

theorem reduceSelectMedian_ne_nil (k : Nat) {xs : List α} (h : xs ≠ []) :
    reduceSelectMedian k xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [reduceSelectMedian, List.length_cons]
    split <;> simp

theorem median_reduceSelectMedian (k : Nat) {xs : List α} (hk : k < xs.length) :
    median (reduceSelectMedian k xs) = select k xs := by
  cases xs with
  | nil => simp at hk
  | cons x rest =>
    let xs := x :: rest
    let bounds := scanExtrema rest x x
    have hb := scanExtrema_bounds rest x x
    have hp : ∀ a ∈ xs, bounds.1 ≤ a ∧ a ≤ bounds.2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hb.1, hb.2.1⟩
      · exact hb.2.2 a ha
    change k < xs.length at hk
    change median
      (if xs.length - 1 ≤ 2 * k then
        xs ++ List.replicate (2 * k + 1 - xs.length) bounds.2
      else List.replicate (xs.length - 1 - 2 * k) bounds.1 ++ xs) = select k xs
    by_cases hn : xs.length - 1 ≤ 2 * k
    · let d := 2 * k + 1 - xs.length
      have hcross : ∀ a ∈ xs, ∀ b ∈ List.replicate d bounds.2, a ≤ b := by
        intro a ha b h
        rw [List.eq_of_mem_replicate h]
        exact (hp a ha).2
      rw [if_pos hn, median]
      have hidx : ((xs ++ List.replicate d bounds.2).length - 1) / 2 = k := by
        simp [d]
        omega
      change select (((xs ++ List.replicate d bounds.2).length - 1) / 2) _ = _
      rw [hidx, select_append k xs _ hcross, if_pos hk]
    · let d := xs.length - 1 - 2 * k
      have hcross : ∀ a ∈ List.replicate d bounds.1, ∀ b ∈ xs, a ≤ b := by
        intro a h b hb
        rw [List.eq_of_mem_replicate h]
        exact (hp b hb).1
      rw [if_neg hn, median]
      have hidx : ((List.replicate d bounds.1 ++ xs).length - 1) / 2 = d + k := by
        simp [d]
        omega
      change select (((List.replicate d bounds.1 ++ xs).length - 1) / 2) _ = _
      rw [hidx, select_append (d + k) _ xs hcross, List.length_replicate]
      simp

/-- Charge one unit per traversal step and one per terminating call. -/
def TreduceSelectMedian (k : Nat) (xs : List α) : Nat :=
  match xs with
  | [] => 1
  | _ :: rest =>
    let n := xs.length
    let high := n - 1 ≤ 2 * k
    let d := if high then 2 * k + 1 - n else n - 1 - 2 * k
    1 + (n + 1) + (rest.length + 1) + (d + 1) + ((if high then n else d) + 1)

omit [LinearOrder α] in
theorem TreduceSelectMedian_le (k : Nat) (xs : List α) (hk : k < xs.length) :
    TreduceSelectMedian k xs ≤ 4 * xs.length + 5 := by
  cases xs with
  | nil => simp at hk
  | cons x rest =>
    simp only [TreduceSelectMedian, List.length_cons]
    simp only [List.length_cons] at hk
    split <;> omega

end FunctionalDataStructures.Selection
