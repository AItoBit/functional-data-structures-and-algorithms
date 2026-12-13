import Quick.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

namespace CLRS.Quick.Expect
open Finset Filter Real Asymptotics
noncomputable section

def harmonic (n : ℕ) : ℝ := ∑ i : Fin n, 1 / ((i.val:ℝ)+1)
def cost (n : ℕ) : ℝ := mean (comparisons (n:=n))

theorem harmonic_succ (n : ℕ) : harmonic (n+1) = harmonic n + 1/((n:ℝ)+1) := by
  simp [harmonic,Fin.sum_univ_castSucc]

theorem cost_zero : cost 0 = 0 := by simp [cost,mean_comparisons]

theorem cost_step (n : ℕ) : cost (n+1) = cost n + 2*(harmonic (n+1)-1) := by
  simp only [cost,mean_comparisons]
  rw [Fin.sum_univ_castSucc]
  have zero : (∑ j : Fin (n+1), if Fin.last n < j then
      2 / ((j.val-(Fin.last n).val+1:ℕ):ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [if_neg (not_lt.mpr (Fin.le_last j))]
  rw [zero,add_zero]
  have split (i : Fin n) : (∑ j : Fin (n+1), if i.castSucc < j then
      2 / ((j.val-i.val+1:ℕ):ℝ) else 0) =
      (∑ j : Fin n, if i < j then 2 / ((j.val-i.val+1:ℕ):ℝ) else 0) +
        2 / ((n-i.val+1:ℕ):ℝ) := by
    rw [Fin.sum_univ_castSucc]
    simp
  simp only [Fin.coe_castSucc]
  rw [show (∑ i : Fin n, ∑ j : Fin (n+1), if i.castSucc < j then
    2 / ((j.val-i.val+1:ℕ):ℝ) else 0) = ∑ i : Fin n,
    ((∑ j : Fin n, if i < j then 2 / ((j.val-i.val+1:ℕ):ℝ) else 0) +
    2 / ((n-i.val+1:ℕ):ℝ)) from sum_congr rfl fun i _ => split i]
  rw [sum_add_distrib]
  congr 1
  have E : (∑ i : Fin n, 2 / ((n-i.val+1:ℕ):ℝ)) =
    ∑ i : Fin n, 2 / ((i.val+2:ℕ):ℝ) := by
    apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin n))
    intro i
    congr 2
    have e := i.isLt
    simp [Fin.revPerm,Fin.val_rev]
    omega
  rw [E, harmonic, Fin.sum_univ_succ]
  push_cast
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,div_one,Fin.val_succ,Nat.cast_succ]
  rw [show (1:ℝ) + (∑ i : Fin n, 1 / ((i.val:ℝ)+1+1)) - 1 =
      ∑ i : Fin n, 1 / ((i.val:ℝ)+1+1) by ring, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show ((i.val:ℝ)+1+1) = i.val+2 by ring]
  ring

theorem harmonic_mono : Monotone harmonic :=
  monotone_nat_of_le_succ (fun n => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))

theorem harmonic_at_least_one {n : ℕ} (h : 0 < n) : 1 ≤ harmonic n := by
  have he : harmonic 1 = 1 := by simp [harmonic]
  rw [← he]
  exact harmonic_mono h

theorem cost_mono : Monotone cost :=
  monotone_nat_of_le_succ (fun n => by
    rw [cost_step]
    have hn := harmonic_at_least_one (Nat.zero_lt_succ n)
    linarith)


theorem cost_closed (n : ℕ) : cost n = 2*((n:ℝ)+1)*harmonic n - 4*n := by
  induction n with
  | zero => simp [cost_zero,harmonic]
  | succ n ih =>
    rw [cost_step,ih,harmonic_succ,Nat.cast_succ]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

private theorem log_diff {x : ℝ} (h : 0 < x) :
    1/(x+1) ≤ log (x+1)-log x ∧ log (x+1)-log x ≤ 1/x := by
  have hp : 0 < x+1 := by positivity
  constructor
  · have a := log_le_sub_one_of_pos (div_pos h hp)
    rw [log_div h.ne' hp.ne'] at a
    have e : x/(x+1)-1 = -1/(x+1) := by field_simp
    rw [e] at a
    simpa only [neg_div,neg_sub,neg_neg] using (neg_le_neg a)
  · have a := log_le_sub_one_of_pos (div_pos hp h)
    rw [log_div hp.ne' h.ne'] at a
    have e : (x+1)/x-1 = 1/x := by field_simp
    rwa [e] at a

theorem harmonic_bounds (n : ℕ) : log ((n:ℝ)+1) ≤ harmonic n ∧ harmonic n ≤ 1 + log n := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    constructor
    · linarith [(log_diff (x:=(n:ℝ)+1) (by positivity)).2, ih.1]
    · by_cases hn : n = 0
      · subst n; simp [harmonic]
      linarith [(log_diff (x:=(n:ℝ)) (by positivity)).1, ih.2]

theorem cost_theta : cost =Θ[atTop] (fun n : ℕ => (n:ℝ)*log n) := by
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have H : ∀ᶠ n : ℕ in atTop, n * log n ≤ cost n ∧ cost n ≤ 8*(n*log n) := by
    filter_upwards [top.eventually_ge_atTop 4,eventually_ge_atTop 1] with n a b
    have c : (1:ℝ) ≤ n := by exact_mod_cast b
    obtain ⟨hl,hu⟩ := harmonic_bounds n
    have hh := (log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ n+1)).trans hl
    rw [cost_closed]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ) by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_right c (show 0 ≤ log (n:ℝ) by linarith)]
  constructor
  · apply IsBigO.of_bound 8
    filter_upwards [H,top.eventually_ge_atTop 4] with n h hn
    have e : 0 ≤ (n:ℝ)*log n := mul_nonneg (by positivity) (by linarith)
    simpa [Real.norm_of_nonneg e,Real.norm_of_nonneg (e.trans h.1)] using h.2
  · apply IsBigO.of_bound 1
    filter_upwards [H,top.eventually_ge_atTop 4] with n h hn
    have e : 0 ≤ (n:ℝ)*log n := mul_nonneg (by positivity) (by linarith)
    simpa [Real.norm_of_nonneg e,Real.norm_of_nonneg (e.trans h.1)] using h.1
end
end CLRS.Quick.Expect
