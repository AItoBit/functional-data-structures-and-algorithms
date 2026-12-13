import DisjointSets.WeightedList
import Mathlib.Data.List.Perm.Basic

namespace CLRS.DisjointSets.WeightedList

/-- Figure 21.3 merges each current component with a fresh singleton.
The unweighted heuristic chooses the singleton as the new representative. -/
def naiveFigureWork : ℕ → ℕ
  | 0 => 0
  | n+1 => naiveFigureWork n + n

theorem naiveFigure_exact (n : ℕ) : 2*naiveFigureWork n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [naiveFigureWork,Nat.succ_sub_one,Nat.mul_add] at *
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one] at *
      omega

def weightedFigureWork : ℕ → ℕ
  | 0 => 0
  | n+1 => weightedFigureWork n + min 1 n

theorem weightedFigure_exact (n : ℕ) : weightedFigureWork n = n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : 1 ≤ n+1 := by omega
      rw [weightedFigureWork, ih, min_eq_left h]
      omega

/-- A circular list needs only its tail handle. The head is its tail's
successor. Exchange tail successors so that walking from the winning
tail traverses the loser first, then the winner. -/
def ringOrder (winner loser : List α) : List α := loser ++ winner

theorem ring_members (winner loser : List α) :
    (ringOrder winner loser).Perm (winner ++ loser) := List.perm_append_comm

theorem ring_keeps_tail (winner loser : List α) (h : winner ≠ []) :
    (ringOrder winner loser).getLast? = winner.getLast? :=
  List.getLast?_append_of_ne_nil loser h

/-- With only a head handle, splice immediately after the head by setting
the head successor and the appended list's final successor. The loser
is already traversed to update its representative references. -/
def spliceAfterHead (head : α) (winningTail loser : List α) : List α :=
  head :: (loser ++ winningTail)

theorem splice_members (head : α) (winningTail loser : List α) :
    (spliceAfterHead head winningTail loser).Perm (head :: (winningTail ++ loser)) :=
  List.Perm.cons _ List.perm_append_comm

theorem splice_head (head : α) (winningTail loser : List α) :
    (spliceAfterHead head winningTail loser).head? = some head := rfl

theorem forest_weight_bound (ts : List History) (n : ℕ)
    (h : ∀ t ∈ ts, t.size ≤ n) :
    (ts.map History.work).sum ≤ (ts.map History.size).sum * Nat.log 2 n := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hl := Nat.mul_le_mul_left t.size (Nat.log_mono_right (b:=2) (h t (by simp)))
    have hr := ih (fun q hq => h q (by simp [hq]))
    have ha := t.aggregate
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

end CLRS.DisjointSets.WeightedList
