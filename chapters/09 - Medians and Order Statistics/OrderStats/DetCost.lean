import OrderStats.DetPivot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Worst-case linear work for groups of five or seven -/
namespace CLRS.OrderStats.Det

variable {α : Type*} [LinearOrder α]

theorem children_budget (k : ℕ) (K : k = 5 ∨ k = 7) (xs : List α)
    (H : 140 ≤ xs.length) {p : α}
    (h : IsRank (medians k xs) (((medians k xs).length-1)/2) p) :
    200*((medians k xs).length+(low p xs).length)+(k+3)*xs.length ≤ 200*xs.length ∧
    200*((medians k xs).length+(high p xs).length)+(k+3)*xs.length ≤ 200*xs.length := by
  rcases K with rfl|rfl
  · have E := pivot_five xs h
    rw [medians_length,groups_length 5 (by decide)]
    norm_num
    omega
  · have E := pivot_seven xs h
    rw [medians_length,groups_length 7 (by decide)]
    norm_num
    omega

theorem run_linear (k : ℕ) (K : k = 5 ∨ k = 7) (xs : List α) (rank : ℕ) :
    (run k xs rank).2 ≤ 200*xs.length := by
  by_cases H : 140 ≤ xs.length
  · have hk : 0 < k := by omega
    let m := medians k xs
    have hm : m.length < xs.length := medians_shrinks k (by omega) (by omega)
    have mp : 0 < m.length := medians_pos k hk (by omega)
    obtain ⟨p,e,h⟩ := select_correct k m (rank:=(m.length-1)/2) (by omega)
    unfold select at e
    have hp : p ∈ xs := medians_mem hk (rank_mem h)
    have B := children_budget k K xs H h
    have C := run_linear k K m ((m.length-1)/2)
    rw [run,dif_pos ⟨hk,H⟩]
    dsimp only
    rw [dif_pos hm]
    rw [e]
    simp only [dif_pos hp]
    split
    · have R := run_linear k K (low p xs) rank
      exact (Nat.add_le_add_right (Nat.add_le_add C R) _).trans (by simp only [Nat.mul_add] at B; exact B.1)
    · split
      · have R := run_linear k K (high p xs) (rank-countLE p xs)
        exact (Nat.add_le_add_right (Nat.add_le_add C R) _).trans (by simp only [Nat.mul_add] at B; exact B.2)
      · have R : 200*m.length + (k+3)*xs.length ≤ 200*xs.length :=
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _).trans B.1
        exact (Nat.add_le_add_right C _).trans R
  · rw [run,dif_neg (by omega)]
    rw [pow_two,Nat.mul_comm 200]
    exact Nat.mul_le_mul_left _ (by omega)
termination_by xs.length
decreasing_by
  all_goals first | exact hm | exact low_shrinks (by assumption) | exact high_shrinks (by assumption)

theorem select_five (xs : List α) {i : ℕ} (hi : i < xs.length) :
    (∃ x, select 5 xs i = some x ∧ IsRank xs i x) ∧ (run 5 xs i).2 ≤ 200*xs.length :=
  ⟨select_correct _ _ hi, run_linear _ (Or.inl rfl) _ _⟩

theorem select_seven (xs : List α) {i : ℕ} (hi : i < xs.length) :
    (∃ x, select 7 xs i = some x ∧ IsRank xs i x) ∧ (run 7 xs i).2 ≤ 200*xs.length :=
  ⟨select_correct _ _ hi, run_linear _ (Or.inr rfl) _ _⟩

end CLRS.OrderStats.Det
