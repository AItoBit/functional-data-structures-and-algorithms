import Quick.CoreCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CLRS.Quick.Core
variable {α : Type*} [LinearOrder α]

theorem last_step (p r : ℕ) (A : Arr α) (h : 0 < p ∧ p < r) :
    quick lastPivot p r A =
      let z := partition p r A
      let left := quick lastPivot p (z.1-1) z.2
      let right := quick lastPivot (z.1+1) r left.1
      (right.1, 1 + left.2.1 + right.2.1, r-p + left.2.2 + right.2.2) := by
  rw [quick,dif_pos h]
  dsimp only
  rw [randomPartition_last p r A h.2.le]

/-- Every execution uses at most n−1 random draws and at least ⌊n/2⌋
for a block of n keys. Both extremes therefore grow linearly. -/
theorem draws_bounds (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (hp : 0 < p) :
    (r+1-p)/2 ≤ (quick choose p r A).2.1 ∧
      (quick choose p r A).2.1 ≤ r-p := by
  rw [quick]
  split
  · rename_i h
    obtain ⟨hz,_,_⟩ := randomPartition_spec p r A h.2.le (select choose p r A h.2.le)
    let z := randomPartition p r A (select choose p r A h.2.le)
    change Parted p z.1 r z.2 at hz
    obtain ⟨al,au⟩ := draws_bounds choose p (z.1-1) z.2 hp
    obtain ⟨bl,bu⟩ := draws_bounds choose (z.1+1) r (quick choose p (z.1-1) z.2).1 (by omega)
    have a := hz.1
    have b := hz.2.1
    change (r+1-p)/2 ≤ 1 + (quick choose p (z.1-1) z.2).2.1 +
      (quick choose (z.1+1) r (quick choose p (z.1-1) z.2).1).2.1 ∧
        1 + (quick choose p (z.1-1) z.2).2.1 +
        (quick choose (z.1+1) r (quick choose p (z.1-1) z.2).1).2.1 ≤ r-p
    omega
  · simp
    omega
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; have := hz.1; have := hz.2.1; omega

theorem scan_all_gt {A : Arr α} {x : α} {j i f : ℕ} (r : ℕ)
    (h : ∀ k, j ≤ k → k < j+f → x < A k) :
    scan r x f i j A = (i,A) := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    rw [scan,if_neg (not_le_of_gt (h j le_rfl (by omega)))]
    exact ih (by intro k a b; exact h k (by omega) (by omega))

theorem partition_min_last (p r : ℕ) (A : Arr α) (h : p ≤ r)
    (le : ∀ i, p ≤ i → i < r → A r < A i) :
    partition p r A = (p,swap A p r) := by
  unfold partition
  rw [scan_all_gt r (by intro k a b; exact le k a (by omega))]

/-- Twice binomial(n,2), used to state exact costs without rounding. -/
def twicePairs (n : ℕ) := n*(n-1)

theorem twicePairs_succ (n : ℕ) : twicePairs (n+1) = twicePairs n + 2*n := by
  unfold twicePairs
  cases n with
  | zero => rfl
  | succ n => simp [Nat.succ_sub_one]; ring

/-- Last-pivot comparisons in the monotone increasing and all-equal cases. -/
theorem monotone_cost (p r : ℕ) (A : Arr α) (hp : 0 < p)
    (mono : SortedOn p r A) :
    (quicksort p r A).2.1 = r-p ∧
    2*(quicksort p r A).2.2 = twicePairs (r+1-p) := by
  unfold quicksort
  by_cases h : 0 < p ∧ p < r
  · rw [last_step p r A h,
      partition_max_last p r A h.2.le (fun i a b => mono i r a b le_rfl)]
    have rec := monotone_cost p (r-1) A hp (by intro i j a b c; exact mono i j a b (by omega))
    have z (B : Arr α) : quick lastPivot (r+1) r B = (B,0,0) := by rw [quick, dif_neg (by omega)]
    simp only [z,zero_add,add_zero] at *
    change 1 + (quick lastPivot p (r-1) A).2.1 = r-p ∧
      2*(r-p + (quick lastPivot p (r-1) A).2.2) = twicePairs (r+1-p)
    change (quick lastPivot p (r-1) A).2.1 = r-1-p ∧
      2*(quick lastPivot p (r-1) A).2.2 = twicePairs (r-1+1-p) at rec
    have e : r+1-p = (r-1+1-p)+1 := by omega
    rw [e,twicePairs_succ]
    omega
  · rw [quick,dif_neg h]
    have e : r+1-p = 0 ∨ r+1-p = 1 := by omega
    rcases e with e|e <;> simp [e,twicePairs,show r-p = 0 by omega]
termination_by r+1-p
decreasing_by omega

def ReverseOn (p r : ℕ) (A : Arr α) : Prop :=
  ∀ i j, p ≤ i → i < j → j ≤ r → A j < A i

/-- Reverse-ordered blocks lose the minimum first, then the maximum.
The surviving middle block remains strictly reverse ordered. -/
theorem reverse_cost (p r : ℕ) (A : Arr α) (hp : 0 < p) (rev : ReverseOn p r A) :
    (quicksort p r A).2.1 = r-p ∧
    2*(quicksort p r A).2.2 = twicePairs (r+1-p) := by
  unfold quicksort
  by_cases h : 0 < p ∧ p < r
  · let B := swap A p r
    rw [last_step p r A h,
      partition_min_last p r A h.2.le (fun i a b => rev i r a b le_rfl)]
    change 1 + (quick lastPivot p (p-1) B).2.1 +
        (quick lastPivot (p+1) r (quick lastPivot p (p-1) B).1).2.1 = r-p ∧
      2*(r-p + (quick lastPivot p (p-1) B).2.2 +
        (quick lastPivot (p+1) r (quick lastPivot p (p-1) B).1).2.2) = twicePairs (r+1-p)
    have z : quick lastPivot p (p-1) B = (B,0,0) := by rw [quick,dif_neg (by omega)]
    rw [z]
    simp only [add_zero]
    by_cases h2 : p+1 < r
    · have maxB : ∀ i, p+1 ≤ i → i ≤ r → B i ≤ B r := by
        intro i a b
        by_cases e : i = r
        · rw [e]
        unfold B
        rw [swap_right,swap_other _ (by omega) e]
        exact (rev p i le_rfl (by omega) b).le
      have m (i j : ℕ) (a : p+1 ≤ i) (b : i < j) (c : j ≤ r-1) : B j < B i := by
        unfold B
        rw [swap_other _ (by omega) (by omega),swap_other _ (by omega) (by omega)]
        exact rev i j (by omega) b (by omega)
      have rec := reverse_cost (p+1) (r-1) B (by omega) m
      have e : quick lastPivot (r+1) r (quick lastPivot (p+1) (r-1) B).1 =
          ((quick lastPivot (p+1) (r-1) B).1,0,0) := by rw [quick,dif_neg (by omega)]
      rw [last_step (p+1) r B ⟨by omega,h2⟩,
        partition_max_last _ _ _ (by omega) maxB]
      simp only [e,add_zero]
      change (quick lastPivot (p+1) (r-1) B).2.1 = r-1-(p+1) ∧
        2*(quick lastPivot (p+1) (r-1) B).2.2 = twicePairs (r-1+1-(p+1)) at rec
      have hx : r+1-p = (r-1+1-(p+1))+1+1 := by omega
      rw [hx,twicePairs_succ,twicePairs_succ]
      omega
    · have er : r = p+1 := by omega
      have zz : quick lastPivot (p+1) r B = (B,0,0) := by rw [quick,dif_neg (by omega)]
      rw [zz]
      have hlen : r+1-p = 2 := by omega
      simp [hlen,twicePairs,show r-p = 1 by omega]
  · rw [quick,dif_neg h]
    have e : r+1-p = 0 ∨ r+1-p = 1 := by omega
    rcases e with e|e <;> simp [e,twicePairs,show r-p = 0 by omega]
termination_by r+1-p
decreasing_by omega

theorem equal_cost (p r : ℕ) (A : Arr α) (hp : 0 < p)
    (eq : ∀ i, p ≤ i → i ≤ r → A i = A r) :
    (quicksort p r A).2.1 = r-p ∧
    2*(quicksort p r A).2.2 = twicePairs (r+1-p) :=
  monotone_cost p r A hp (by intro i j a b c; rw [eq i a (by omega),eq j (by omega) c])

end CLRS.Quick.Core
