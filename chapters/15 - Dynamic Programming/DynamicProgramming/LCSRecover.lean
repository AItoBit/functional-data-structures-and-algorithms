import DynamicProgramming.LCSRows

namespace CLRS.DynamicProgramming.LCS
variable {α : Type*} [DecidableEq α]

def rowTable (ys : Array α) : List α → List (Array ℕ)
  | [] => [Array.replicate ys.size 0]
  | x :: xs =>
    let below := rowTable ys xs
    compactLoop x ys ys.size 0 (below.headD #[]) :: below

@[simp] theorem rowTable_head (xs : List α) (ys : Array α) :
    (rowTable ys xs).headD #[] = compactRows ys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change compactLoop x ys ys.size 0 ((rowTable ys xs).headD #[]) = _
    rw [ih,compactRows]

theorem rowTable_length (xs : List α) (ys : Array α) :
    (rowTable ys xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rowTable, ih]

omit [DecidableEq α] in
@[simp] theorem drop_cons_cell (x : α) (xs : List α) (i : ℕ) :
    (x::xs).drop (i+1) = xs.drop i := rfl

theorem rowTable_drop (xs : List α) (ys : Array α) (i : ℕ) :
    (rowTable ys xs).drop i = if i ≤ xs.length then rowTable ys (xs.drop i) else [] := by
  induction xs generalizing i with
  | nil => cases i <;> simp [rowTable]
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [rowTable, drop_cons_cell, List.length_cons, Nat.succ_le_succ_iff]
      exact ih i

def lookup (a : Array (Array ℕ)) (i j : ℕ) := (a.getD i #[]).getD j 0

theorem lookup_value (xs : List α) (ys : Array α) (i j : ℕ) :
    lookup (rowTable ys xs).toArray i j = value (xs.drop i) ys j := by
  by_cases hi : i ≤ xs.length
  · have hlt : i < (rowTable ys xs).toArray.size := by
      simp only [List.size_toArray, rowTable_length]; omega
    have row : (rowTable ys xs).toArray.getD i #[] = compactRows ys (xs.drop i) := by
      have e := congrArg (fun l : List (Array ℕ) => l.headD #[]) (rowTable_drop xs ys i)
      change ((rowTable ys xs).drop i).headD #[] =
        (if i ≤ xs.length then rowTable ys (xs.drop i) else []).headD #[] at e
      rw [if_pos hi, rowTable_head, List.drop_eq_getElem_cons (by simpa using hlt)] at e
      simpa [Array.getD, hlt] using e
    unfold lookup
    rw [row]
    by_cases hj : j < ys.size
    · exact (compactRows_spec _ _).2 j hj
    · rw [value_end _ _ _ (by omega),getD_default _ _ (by rw [(compactRows_spec _ _).1]; omega)]
  · have hi' : (rowTable ys xs).toArray.size ≤ i := by
      simp only [List.size_toArray, rowTable_length]; omega
    simp [lookup, Array.getD, Nat.not_lt_of_ge hi', value, List.drop_of_length_le (by omega : xs.length ≤ i)]

/-- Reconstruct from length entries alone. The count is the number of
interior cells inspected; ties go down, exactly as in the length recurrence. -/
def recover (score : ℕ → ℕ → ℕ) (xs ys : List α) (i j : ℕ) : List α × ℕ :=
  match xs, ys with
  | [], _ | _, [] => ([],0)
  | x::xt, y::yt =>
    if x = y then
      let out := recover score xt yt (i+1) (j+1)
      (x::out.1, out.2+1)
    else if score (i+1) j ≥ score i (j+1) then
      let out := recover score xt (y::yt) (i+1) j
      (out.1, out.2+1)
    else
      let out := recover score (x::xt) yt i (j+1)
      (out.1,out.2+1)
termination_by xs.length+ys.length
decreasing_by all_goals (simp_wf <;> omega)

theorem recover_spec (score : ℕ → ℕ → ℕ) (xs ys : List α) (i j : ℕ)
    (h : ∀ a b, score (i+a) (j+b) = (recurrence (xs.drop a) (ys.drop b)).length) :
    (recover score xs ys i j).1 = recurrence xs ys ∧
      (recover score xs ys i j).2 ≤ xs.length+ys.length := by
  rw [recover.eq_def]
  cases xs with
  | nil => cases ys <;> simp
  | cons x xt =>
    cases ys with
    | nil => simp
    | cons y yt =>
      rw [recurrence_cons]
      dsimp only
      by_cases e : x = y
      · rw [if_pos e, if_pos e]
        have ih := recover_spec score xt yt (i+1) (j+1)
          (fun a b => by
            rw [show i+1+a = i+(a+1) by omega, show j+1+b = j+(b+1) by omega]
            simpa only [drop_cons_cell] using h (a+1) (b+1))
        exact ⟨by rw [ih.1],by have e := ih.2; simp only [List.length_cons,Prod.snd] at *; omega⟩
      · rw [if_neg e, if_neg e]
        unfold longer
        have left := h 1 0
        have right := h 0 1
        simp only [List.drop_zero, drop_cons_cell, Nat.add_zero] at left right
        rw [left,right]
        split
        · have ih := recover_spec score xt (y::yt) (i+1) j
            (fun a b => by
              rw [show i+1+a = i+(a+1) by omega]
              simpa only [drop_cons_cell] using h (a+1) b)
          exact ⟨ih.1,by have e := ih.2; simp only [List.length_cons,Prod.snd] at *; omega⟩
        · have ih := recover_spec score (x::xt) yt i (j+1)
            (fun a b => by
              rw [show j+1+b = j+(b+1) by omega]
              simpa only [drop_cons_cell] using h a (b+1))
          exact ⟨ih.1,by have e := ih.2; simp only [List.length_cons,Prod.snd] at *; omega⟩
termination_by xs.length+ys.length
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (simp_all only [List.length_cons]; omega)

def fromLengths (xs ys : List α) : List α × ℕ :=
  let table := (rowTable ys.toArray xs).toArray
  recover (lookup table) xs ys 0 0

theorem fromLengths_spec (xs ys : List α) :
    Optimal xs ys (fromLengths xs ys).1 ∧ (fromLengths xs ys).2 ≤ xs.length+ys.length := by
  have h := recover_spec (lookup (rowTable ys.toArray xs).toArray) xs ys 0 0
    (fun a b => by simpa [value] using lookup_value xs ys.toArray a b)
  exact ⟨h.1.symm ▸ recurrence_optimal xs ys, h.2⟩

/-- Keeping the previous row as well as the current row uses exactly two
rows of length |ys|. The in-place variant discards the old row. -/
def twoRows (ys : Array α) (x : α) (xs : List α) : Array ℕ × Array ℕ :=
  let previous := compactRows ys xs
  (previous, compactLoop x ys ys.size 0 previous)

theorem twoRows_space (ys : Array α) (x : α) (xs : List α) :
    (twoRows ys x xs).1.size + (twoRows ys x xs).2.size = 2*ys.size := by
  change (compactRows _ _).size + (compactRows ys (x::xs)).size = _
  rw [(compactRows_spec xs ys).1,(compactRows_spec (x::xs) ys).1]
  omega

end CLRS.DynamicProgramming.LCS
