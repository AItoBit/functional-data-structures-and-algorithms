import DynamicProgramming.LCSRecover

namespace CLRS.DynamicProgramming.LCS
variable {α : Type*} [DecidableEq α]

/-- Tail-recursive traversal of an existing random-access input array.
Together with compactLoop this keeps one mutable row and scalar indices,
even when the longer input is arbitrarily large. -/
def compactOuter (xs ys : Array α) : ℕ → Array ℕ → Array ℕ
  | 0, row => row
  | i+1, row =>
    match xs[i]? with
    | none => row
    | some x => compactOuter xs ys i (compactLoop x ys ys.size 0 row)

theorem compactOuter_spec (xs ys : Array α) (i : ℕ) (h : i ≤ xs.size) :
    compactOuter xs ys i (compactRows ys (xs.toList.drop i)) = compactRows ys xs.toList := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi : i < xs.size := by omega
    rw [compactOuter, Array.getElem?_eq_getElem hi]
    have e := List.drop_eq_getElem_cons (l:=xs.toList) (i:=i) (by simpa using hi)
    rw [Array.getElem_toList hi] at e
    simpa only [e, compactRows] using ih (by omega)

def arrayRows (xs ys : Array α) : Array ℕ :=
  compactOuter xs ys xs.size (Array.replicate ys.size 0)

theorem arrayRows_eq (xs ys : Array α) : arrayRows xs ys = compactRows ys xs.toList := by
  have e : xs.toList.drop xs.size = [] := by simp
  simpa only [arrayRows, e, compactRows] using compactOuter_spec xs ys xs.size (Nat.le_refl _)

def compactLength (xs ys : Array α) :=
  if xs.size ≤ ys.size then (arrayRows ys xs).getD 0 0
  else (arrayRows xs ys).getD 0 0

theorem compactLength_spec (xs ys : Array α) : compactLength xs ys =
    (recurrence xs.toList ys.toList).length := by
  have e : compactLength xs ys = oneRowLength xs.toList ys.toList := by
    simp [compactLength, oneRowLength, arrayRows_eq]
  rw [e,oneRowLength_correct]

theorem arrayRows_space (xs ys : Array α) : (arrayRows xs ys).size = ys.size := by
  rw [arrayRows_eq, (compactRows_spec _ _).1]

end CLRS.DynamicProgramming.LCS
