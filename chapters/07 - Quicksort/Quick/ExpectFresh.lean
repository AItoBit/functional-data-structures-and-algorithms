import Quick.ExpectTrace

/-! # Independent pivot draws at recursive calls

The expectation operator averages the first pivot rank and then the left
and right comparison counts using their respective laws independently.
Its argument is any real-valued observable of the final comparison count.
-/
namespace CLRS.Quick.Expect
open Finset
noncomputable section

def fresh : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | n+1, g =>
    (∑ q : Fin (n+1), fresh q.val (fun a =>
      fresh (n-q.val) (fun b => g (a+b+n)))) / (n+1:ℕ)
termination_by n _g => n
decreasing_by all_goals have := q.isLt; omega

theorem fresh_const (n : ℕ) (c : ℝ) : fresh n (fun _ => c) = c := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [fresh]
    | succ n =>
      rw [fresh]
      simp_rw [ih _ (show n- _ < n+1 from Nat.lt_succ_of_le (Nat.sub_le _ _)),
        ih _ (Fin.isLt _)]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      field_simp

theorem fresh_mono (n : ℕ) {g h : ℕ → ℝ} (le : ∀ a, g a ≤ h a) : fresh n g ≤ fresh n h := by
  induction n using Nat.strong_induction_on generalizing g h with
  | h m ih =>
    cases m with
    | zero => simpa [fresh] using le 0
    | succ n =>
      rw [fresh,fresh]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro q _
      exact ih q.val q.isLt (fun a =>
        ih (n-q.val) (Nat.lt_succ_of_le (Nat.sub_le _ _)) (fun b => le (a+b+n)))

theorem fresh_add (n : ℕ) (g h : ℕ → ℝ) :
    fresh n (fun a => g a + h a) = fresh n g + fresh n h := by
  induction n using Nat.strong_induction_on generalizing g h with
  | h m ih =>
    cases m with
    | zero => simp [fresh]
    | succ n =>
      rw [fresh,fresh,fresh,← add_div,← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro q _
      have hq : n-q.val < n+1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      simp_rw [ih _ hq,ih _ q.isLt]

def freshMean (n : ℕ) : ℝ := fresh n (fun t => t)

theorem freshMean_step (n : ℕ) :
    freshMean (n+1) = ((∑ q : Fin (n+1), (freshMean q.val + freshMean (n-q.val) + n)) / (n+1:ℕ)) := by
  unfold freshMean
  rw [fresh]
  congr 1
  apply sum_congr rfl
  intro q _
  simp_rw [Nat.cast_add,fresh_add,fresh_const]

theorem freshMean_recurrence (n : ℕ) :
    freshMean (n+1) = 2/((n:ℝ)+1)*(∑ q ∈ range (n+1), freshMean q)+n := by
  rw [freshMean_step]
  have symmetry : (∑ q : Fin (n+1), freshMean (n-q.val)) = ∑ q : Fin (n+1), freshMean q.val := by
    apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (n+1)))
    intro q
    simp [Fin.revPerm,Fin.val_rev]
  rw [sum_add_distrib,sum_add_distrib,symmetry,Fin.sum_univ_eq_sum_range,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  field_simp
  ring

theorem freshMean_eq : freshMean = cost := by
  apply recurrence_unique
  · rw [freshMean,fresh,Nat.cast_zero]
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [freshMean_recurrence,Nat.cast_succ]
    ring

theorem mean_mul_const {n : ℕ} (X : Order n → ℝ) (c : ℝ) :
    mean (fun p => X p * c) = mean X * c := by
  unfold mean
  rw [← sum_mul]
  ring

/-- Equation (7.5) with exact comparison toll. After conditioning on a
pivot rank q, the two recursive comparison counts have the fresh means
for sizes q and n−q, and all n other keys are tested once. -/
theorem conditional_pivot_mean (n : ℕ) :
    freshMean (n+1) = mean (fun p : Order (n+1) =>
      ∑ q : Fin (n+1), first univ q p *
        (freshMean q.val + freshMean (n-q.val) + n)) := by
  rw [freshMean_step,mean_sum]
  simp_rw [mean_mul_const,pivot_probability,one_div,mul_comm ((↑(n+1):ℝ)⁻¹),
    ← div_eq_mul_inv]
  simp only [div_eq_mul_inv, sum_mul]


end
end CLRS.Quick.Expect
