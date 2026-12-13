import OrderStats.RandomSelect
import Quick.CoreCases
import Quick.CoreRandom

namespace CLRS.OrderStats.RandomSelect

open CLRS.Quick.Core
variable {α : Type*} [LinearOrder α]

/-- A bounded loop with an explicit work accumulator. Each iteration
updates the active interval and loops on that single interval. -/
def loop (choose : Strategy (α:=α)) (t : ℕ) :
    (fuel p r : ℕ) → Arr α → ℕ → Arr α × ℕ
  | 0, _, _, A, work => (A,work)
  | fuel+1, p, r, A, work =>
    if h : 0 < p ∧ p < r then
      let z := randomPartition p r A (select choose p r A h.2.le)
      let work := work+(r-p)
      if t < z.1 then loop choose t fuel p (z.1-1) z.2 work
      else if z.1 < t then loop choose t fuel (z.1+1) r z.2 work
      else (z.2,work)
    else (A,work)

theorem loop_eq (choose : Strategy (α:=α)) (t fuel p r : ℕ) (A : Arr α)
    (work : ℕ) (enough : r+1-p ≤ fuel) :
    loop choose t fuel p r A work = ((run choose p t r A).1, work + (run choose p t r A).2) := by
  induction fuel generalizing p r A work with
  | zero =>
    rw [loop,run,dif_neg (by omega)]
    simp
  | succ fuel ih =>
    rw [loop,run]
    by_cases h : 0 < p ∧ p < r
    · simp only [dif_pos h]
      let z := randomPartition p r A (select choose p r A h.2.le)
      have H : Parted p z.1 r z.2 :=
        (randomPartition_spec p r A h.2.le (select choose p r A h.2.le)).1
      have hp := H.1
      have hr := H.2.1
      let ans := if t < z.1 then ((run choose p t (z.1-1) z.2).1,r-p+(run choose p t (z.1-1) z.2).2)
        else if z.1 < t then ((run choose (z.1+1) t r z.2).1,r-p+(run choose (z.1+1) t r z.2).2)
        else (z.2,r-p)
      change (if t < z.1 then loop choose t fuel p (z.1-1) z.2 (work+(r-p))
        else if z.1 < t then loop choose t fuel (z.1+1) r z.2 (work+(r-p))
        else (z.2,work+(r-p))) = (ans.1,work+ans.2)
      dsimp only [ans]
      by_cases l : t < z.1
      · simp only [if_pos l]
        rw [ih _ _ _ _ (by omega)]
        simp [Nat.add_assoc]
      · simp only [if_neg l]
        by_cases g : z.1 < t
        · simp only [if_pos g]
          rw [ih _ _ _ _ (by omega)]
          simp [Nat.add_assoc]
        · simp only [if_neg g]
    · simp [h]

def iterative (choose : Strategy (α:=α)) (p t r : ℕ) (A : Arr α) :=
  loop choose t (r+1-p) p r A 0

theorem iterative_eq (choose : Strategy (α:=α)) (p t r : ℕ) (A : Arr α) :
    iterative choose p t r A = run choose p t r A := by
  simp [iterative, loop_eq]

theorem comparisons_upper (choose : Strategy (α:=α)) (p t r : ℕ) (A : Arr α) :
    2 * (run choose p t r A).2 ≤ twicePairs (r+1-p) := by
  have monotone_pairs (a b : ℕ) (h : a ≤ b) : twicePairs a ≤ twicePairs b :=
    Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  rw [run]
  split
  · rename_i h
    let z := randomPartition p r A (select choose p r A h.2.le)
    have H : Parted p z.1 r z.2 :=
      (randomPartition_spec p r A h.2.le (select choose p r A h.2.le)).1
    have pq := H.1
    have qr := H.2.1
    have N : r+1-p = (r-p)+1 := by omega
    rw [N, twicePairs_succ]
    change 2*(if t < z.1 then (_, r-p+(run choose p t (z.1-1) z.2).2)
      else if z.1 < t then (_,r-p+(run choose (z.1+1) t r z.2).2)
      else (z.2,r-p)).2 ≤ _
    by_cases l : t < z.1
    · simp only [if_pos l]
      have induction := comparisons_upper choose p t (z.1-1) z.2
      have hB := induction.trans (monotone_pairs _ (r-p) (by omega))
      omega
    · simp only [if_neg l]
      by_cases g : z.1 < t
      · simp only [if_pos g]
        have induction := comparisons_upper choose (z.1+1) t r z.2
        have hB := induction.trans (monotone_pairs _ (r-p) (by omega))
        omega
      · simp only [if_neg g]
        omega
  · simp
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega

def exerciseInput : List ℕ := [3,2,9,0,7,5,4,8,6,1]

/-- Offsets chosen at successive right endpoints, selecting pivots
9, 8, 7, ..., 1. -/
def worstTape : List ℕ := [2, 7, 4, 4, 5, 4, 0, 1, 1]

def exerciseChoice : Strategy (α:=ℕ) := fun _ r _ => worstTape[10-r]?.getD 0

theorem exercise_worst :
    (iterative exerciseChoice 1 1 10 (array exerciseInput)).1 1 = 0 ∧
    (iterative exerciseChoice 1 1 10 (array exerciseInput)).2 = 45 := by decide +kernel

theorem exercise_worst_run :
    selectKey exerciseChoice 1 10 1 (array exerciseInput) = 0 ∧
    (run exerciseChoice 1 1 10 (array exerciseInput)).2 = 45 := by
  simpa only [iterative_eq,selectKey] using exercise_worst


/-- The selected pivot values on one run with a bounded tape. -/
def pivots (choose : Strategy (α:=α)) (t : ℕ) :
    (fuel p r : ℕ) → Arr α → List α
  | 0, _, _, _ => []
  | fuel+1, p, r, A =>
    if h : 0 < p ∧ p < r then
      let z := randomPartition p r A (select choose p r A h.2.le)
      z.2 z.1 ::
        if t < z.1 then pivots choose t fuel p (z.1-1) z.2
        else if z.1 < t then pivots choose t fuel (z.1+1) r z.2
        else []
    else []

theorem exercise_pivots :
    pivots exerciseChoice 1 10 1 10 (array exerciseInput) = [9,8,7,6,5,4,3,2,1] := by
  decide +kernel

end CLRS.OrderStats.RandomSelect
