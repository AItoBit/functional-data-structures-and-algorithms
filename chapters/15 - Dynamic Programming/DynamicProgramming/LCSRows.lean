import DynamicProgramming.LCS

namespace CLRS.DynamicProgramming.LCS
variable {α : Type*} [DecidableEq α]

@[simp] theorem recurrence_nil_right (xs : List α) : recurrence xs [] = [] := by
  cases xs <;> rw [recurrence.eq_def]

@[simp] theorem recurrence_nil_left (ys : List α) : recurrence [] ys = [] := by
  cases ys <;> rw [recurrence.eq_def]

def value (xs : List α) (ys : Array α) (j : ℕ) : ℕ :=
  (recurrence xs (ys.toList.drop j)).length

theorem value_end (xs : List α) (ys : Array α) (j : ℕ) (h : ys.size ≤ j) :
    value xs ys j = 0 := by
  have hd : ys.toList.drop j = [] := List.drop_of_length_le (by simpa using h)
  simp [value, hd]

theorem value_step (x : α) (xs : List α) (ys : Array α) (j : ℕ) (h : j < ys.size) :
    value (x :: xs) ys j = if x = ys[j] then value xs ys (j+1) + 1
      else max (value xs ys j) (value (x :: xs) ys (j+1)) := by
  have hd := List.drop_eq_getElem_cons (l := ys.toList) (i := j) (by simpa using h)
  unfold value
  rw [hd, Array.getElem_toList h, recurrence_cons]
  by_cases e : x = ys[j]
  · simp [e]
  · rw [if_neg e, if_neg e]
    unfold longer
    by_cases q : (recurrence (x :: xs) (ys.toList.drop (j+1))).length ≤
        (recurrence xs (ys[j] :: ys.toList.drop (j+1))).length
    · simp [q]
    · simp [q, Nat.le_of_not_ge q, max_eq_right (Nat.le_of_not_ge q)]

/-- Tail-recursive update from right to left. The saved diagonal is an old
entry of the one length row. There is no stored sentinel column. -/
def compactLoop (x : α) (ys : Array α) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, a => a
  | j+1, diag, a =>
    let old := a.getD j 0
    let right := a.getD (j+1) 0
    let new := if x = ys.getD j x then diag+1 else max old right
    compactLoop x ys j old (a.setIfInBounds j new)

theorem getD_set (a : Array ℕ) (i j v : ℕ) (h : i < a.size) :
    (a.setIfInBounds i v).getD j 0 = if i = j then v else a.getD j 0 := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hj : j < a.size
  · rw [dif_pos hj]
    change (a.setIfInBounds i v)[j]'(by simpa using hj) = _
    rw [Array.getElem_setIfInBounds hj, dif_pos hj]
    rfl
  · rw [dif_neg hj,dif_neg hj,if_neg (by omega)]

theorem getD_default (a : Array ℕ) (i : ℕ) (h : a.size ≤ i) : a.getD i 0 = 0 := by
  simp [Array.getD, Nat.not_lt_of_ge h]

theorem compactLoop_spec (x : α) (xs : List α) (ys : Array α) (k diag : ℕ) (a : Array ℕ)
    (sz : a.size = ys.size) (le : k ≤ ys.size)
    (below : ∀ i < k, a.getD i 0 = value xs ys i)
    (current : ∀ i, k ≤ i → i < ys.size → a.getD i 0 = value (x :: xs) ys i)
    (hd : diag = value xs ys k) :
    (compactLoop x ys k diag a).size = ys.size ∧
      ∀ i < ys.size, (compactLoop x ys k diag a).getD i 0 = value (x :: xs) ys i := by
  induction k generalizing diag a with
  | zero => exact ⟨sz,fun i hi => current i (Nat.zero_le _) hi⟩
  | succ k ih =>
    have hk : k < ys.size := by omega
    have old := below k (Nat.lt_succ_self _)
    have right : a.getD (k+1) 0 = value (x :: xs) ys (k+1) := by
      by_cases h : k+1 < ys.size
      · exact current _ (Nat.le_refl _) h
      · rw [getD_default _ _ (by omega),value_end _ _ _ (by omega)]
    have sym : ys.getD k x = ys[k] := by simp [Array.getD, hk]
    let n := if x = ys.getD k x then diag+1 else max (a.getD k 0) (a.getD (k+1) 0)
    have hn : n = value (x :: xs) ys k := by
      dsimp [n]
      rw [sym, hd, old, right, value_step x xs ys k hk]
    rw [compactLoop]
    apply ih (a.getD k 0) (a.setIfInBounds k n) (by simpa using sz) (by omega)
    · intro i hi
      rw [getD_set _ _ _ _ (by omega), if_neg (by omega), below i (by omega)]
    · intro i hi hib
      rw [getD_set _ _ _ _ (by omega)]
      by_cases e : k = i
      · subst i; simpa using hn
      · rw [if_neg e, current i (by omega) hib]
    · exact old

def compactRows (ys : Array α) : List α → Array ℕ
  | [] => Array.replicate ys.size 0
  | x :: xs => compactLoop x ys ys.size 0 (compactRows ys xs)

theorem compactRows_spec (xs : List α) (ys : Array α) :
    (compactRows ys xs).size = ys.size ∧
      ∀ i < ys.size, (compactRows ys xs).getD i 0 = value xs ys i := by
  induction xs with
  | nil =>
    simp only [compactRows, Array.size_replicate, true_and]
    intro i hi
    simp [value, Array.getD, hi]
  | cons x xs ih =>
    rw [compactRows]
    exact compactLoop_spec x xs ys _ 0 (compactRows ys xs) ih.1 (Nat.le_refl _) ih.2
      (fun _ hl hu => by omega) (value_end xs ys ys.size (Nat.le_refl _)).symm

def oneRowLength (xs ys : List α) : ℕ :=
  if xs.length ≤ ys.length then (compactRows xs.toArray ys).getD 0 0
  else (compactRows ys.toArray xs).getD 0 0

theorem recurrence_symm_length (xs ys : List α) :
    (recurrence xs ys).length = (recurrence ys xs).length := by
  obtain ⟨a,b,c⟩ := recurrence_optimal xs ys
  obtain ⟨d,e,f⟩ := recurrence_optimal ys xs
  exact Nat.le_antisymm (f _ b a) (c _ e d)

theorem compactRows_head (xs ys : List α) :
    (compactRows ys.toArray xs).getD 0 0 = (recurrence xs ys).length := by
  cases ys with
  | nil =>
    rw [getD_default _ _ (by rw [(compactRows_spec xs _).1]; simp)]
    simp
  | cons y ys =>
    simpa [value] using (compactRows_spec xs (y::ys).toArray).2 0 (by simp)

theorem oneRowLength_correct (xs ys : List α) :
    oneRowLength xs ys = (recurrence xs ys).length := by
  unfold oneRowLength
  simp only [compactRows_head]
  split
  · exact recurrence_symm_length ys xs
  · rfl

theorem oneRow_space (xs ys : List α) :
    (if xs.length ≤ ys.length then (compactRows xs.toArray ys).size
      else (compactRows ys.toArray xs).size) = min xs.length ys.length := by
  simp only [(compactRows_spec _ _).1, List.size_toArray]
  split
  · simp only [min_eq_left ‹_›]
  · exact (min_eq_right (by omega)).symm

end CLRS.DynamicProgramming.LCS
