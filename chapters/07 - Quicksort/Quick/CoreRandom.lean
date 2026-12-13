import Quick.CoreMean

namespace CLRS.Quick.Core
variable {α : Type*} [LinearOrder α]

theorem quick_step (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α)
    (h : 0 < p ∧ p < r) :
    quick choose p r A =
      let z := randomPartition p r A (select choose p r A h.2.le)
      let left := quick choose p (z.1-1) z.2
      let right := quick choose (z.1+1) r left.1
      (right.1, 1 + left.2.1 + right.2.1, r-p + left.2.2 + right.2.2) := by
  rw [quick,dif_pos h]

theorem twicePairs_split (a b : ℕ) :
    twicePairs a + twicePairs b + 2*(a+b) ≤ twicePairs (a+b+1) := by
  have E : twicePairs (a+b+1) =
      twicePairs a + twicePairs b + 2*(a+b) + 2*a*b := by
    unfold twicePairs
    cases a <;> cases b <;> simp [Nat.succ_sub_one] <;> ring
  rw [E]
  omega

theorem upper_comparisons (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (hp : 0 < p) :
    2*(quick choose p r A).2.2 ≤ twicePairs (r+1-p) := by
  by_cases h : 0 < p ∧ p < r
  · rw [quick_step choose p r A h]
    let z := randomPartition p r A (select choose p r A h.2.le)
    let L := quick choose p (z.1-1) z.2
    let R := quick choose (z.1+1) r L.1
    have H := (randomPartition_spec p r A h.2.le (select choose p r A h.2.le)).1
    have a : p ≤ z.1 := H.1
    have b : z.1 ≤ r := H.2.1
    have lc := upper_comparisons choose p (z.1-1) z.2 hp
    have rc := upper_comparisons choose (z.1+1) r L.1 (by omega)
    have m := twicePairs_split (z.1-1+1-p) (r+1-(z.1+1))
    have s : z.1-1+1-p + (r+1-(z.1+1)) + 1 = r+1-p := by omega
    rw [s] at m
    change 2*(r-p + L.2.2 + R.2.2) ≤ _
    change 2*L.2.2 ≤ _ at lc
    change 2*R.2.2 ≤ _ at rc
    omega
  · rw [quick,dif_neg h]
    exact Nat.zero_le _
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega

/-- A legal path of random choices selects the minimum every time. This
path exists for every distinct input, regardless of its initial order. -/
noncomputable def minimumChoice : Strategy (α:=α) := by
  classical
  exact fun p r A => if h : p ≤ r ∧ DistinctOn p r A then
    ((rankEquiv h.1 h.2).symm ⟨0,by have := h.1; omega⟩).val else 0

theorem minimumChoice_split {p r : ℕ} {A : Arr α} (h : p ≤ r) (d : DistinctOn p r A) :
    (randomPartition p r A (select minimumChoice p r A h)).1 = p := by
  let zero : Fin (r+1-p) := ⟨0,by omega⟩
  let i := (rankEquiv h d).symm zero
  have e : select minimumChoice p r A h = i := by
    apply Fin.ext
    change minimumChoice p r A % (r+1-p) = i.val
    unfold minimumChoice
    rw [dif_pos ⟨h,d⟩]
    change i.val % (r+1-p) = i.val
    exact Nat.mod_eq_of_lt i.isLt
  have w : rankSelection p r A h i = zero := (rankEquiv h d).apply_symm_apply zero
  have v := congrArg Fin.val w
  change (randomPartition p r A i).1-p = 0 at v
  have lo := (randomPartition_spec p r A h i).1.1
  rw [e]
  omega

theorem worst_comparisons (p r : ℕ) (A : Arr α) (hp : 0 < p) (d : DistinctOn p r A) :
    (quick minimumChoice p r A).2.1 = r-p ∧
    2*(quick minimumChoice p r A).2.2 = twicePairs (r+1-p) := by
  by_cases h : 0 < p ∧ p < r
  · rw [quick_step minimumChoice p r A h]
    let T := randomPartition p r A (select minimumChoice p r A h.2.le)
    have splitAt : T.1 = p := minimumChoice_split h.2.le d
    have perm : Permutes p r A T.2 :=
      (randomPartition_spec p r A h.2.le (select minimumChoice p r A h.2.le)).2.2
    change 1 + (quick minimumChoice p (T.1-1) T.2).2.1 +
        (quick minimumChoice (T.1+1) r (quick minimumChoice p (T.1-1) T.2).1).2.1 = r-p ∧
      2*(r-p + (quick minimumChoice p (T.1-1) T.2).2.2 +
        (quick minimumChoice (T.1+1) r (quick minimumChoice p (T.1-1) T.2).1).2.2) = twicePairs (r+1-p)
    rw [splitAt]
    have z : quick minimumChoice p (p-1) T.2 = (T.2,0,0) := by
      rw [quick,dif_neg (by omega)]
    rw [z]
    dsimp only
    have dp := perm.distinct d
    have ds : DistinctOn (p+1) r T.2 := by
      intro i hi j hj e
      exact dp ⟨by have := hi.1; omega,hi.2⟩ ⟨by have := hj.1; omega,hj.2⟩ e
    have ih := worst_comparisons (p+1) r T.2 (by omega) ds
    have m : r+1-p = (r+1-(p+1))+1 := by omega
    rw [m,twicePairs_succ]
    omega
  · rw [quick,dif_neg h]
    have e : r+1-p = 0 ∨ r+1-p = 1 := by omega
    rcases e with e|e <;> simp [e,twicePairs,show r-p = 0 by omega]
termination_by r+1-p
decreasing_by omega


/-- Randomly swapping two equal entries leaves the input unchanged. The
usual two-way partition still sends all other entries into its left branch. -/
theorem randomPartition_equal (p r : ℕ) (A : Arr α) (h : p ≤ r) (i : Fin (r+1-p))
    (eq : ∀ j, p ≤ j → j ≤ r → A j = A r) :
    randomPartition p r A i = (r,A) := by
  have iv := i.isLt
  have e : swap A (p+i.val) r = A := by
    funext j
    by_cases hj : j = p+i.val
    · subst j
      rw [swap_left,eq (p+i.val) (by omega) (by omega)]
    by_cases hk : j = r
    · subst j
      rw [swap_right,eq (p+i.val) (by omega) (by omega)]
    exact swap_other A hj hk
  unfold randomPartition
  rw [e]
  exact partition_equal p r A h eq

/-- Problem 7-2(a) for the actual two-way algorithm. Every legal
choice path on a constant block incurs exactly n(n−1)/2 comparisons. -/
theorem random_equal_cost (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α)
    (hp : 0 < p) (e : ∀ j, p ≤ j → j ≤ r → A j = A r) :
    (quick choose p r A).2.1 = r-p ∧
    2*(quick choose p r A).2.2 = twicePairs (r+1-p) := by
  by_cases h : 0 < p ∧ p < r
  · rw [quick_step choose p r A h,
      randomPartition_equal p r A h.2.le (select choose p r A h.2.le) e]
    have z (B : Arr α) : quick choose (r+1) r B = (B,0,0) := by
      rw [quick,dif_neg (by omega)]
    simp only [z,add_zero]
    have he (j : ℕ) (a : p ≤ j) (b : j ≤ r-1) : A j = A (r-1) :=
      (e j a (by omega)).trans (e (r-1) (by omega) (by omega)).symm
    have H := random_equal_cost choose p (r-1) A hp he
    have m : r+1-p = (r-1+1-p)+1 := by omega
    rw [m,twicePairs_succ]
    omega
  · rw [quick,dif_neg h]
    have e : r+1-p = 0 ∨ r+1-p = 1 := by omega
    rcases e with e|e <;> simp [e,twicePairs,show r-p = 0 by omega]
termination_by r+1-p
decreasing_by omega

end CLRS.Quick.Core
