import Prob.Streak

/-! # Avoiding a streak

A one-step recurrence accounts for overlapping windows. A new run can be
created at the left endpoint exactly when the old path avoided the run
and began with one fewer head. The resulting exponential bound saves a
factor of the run length compared with testing disjoint blocks alone. -/

namespace CLRS.Prob.Streak
open Real
noncomputable section

def edge (k j : ℕ) (t : List Bool) : ℝ :=
  if longest t < k+1 ∧ front t = j then 1 else 0

theorem failure_step (n k : ℕ) :
    failure (n+1) (k+1) + avg n (edge k k)/2 = failure n (k+1) := by
  have ht : (fun t => miss (k+1) (true::t) + edge k k t) = miss (k+1) := by
    funext t
    have := front_le t
    simp only [miss, edge, longest, front]
    split_ifs <;> first | omega | norm_num
  have hf : (fun t => miss (k+1) (false::t)) = miss (k+1) := by
    funext t
    simp [miss, longest, front]
  have e := avg_add n (fun t => miss (k+1) (true::t)) (edge k k)
  rw [ht] at e
  unfold failure
  rw [avg, hf]
  linarith

theorem failure_mono (k : ℕ) : Antitone (fun n => failure n (k+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : 0 ≤ avg n (edge k k) :=
    (avg_const n 0).symm.le.trans (avg_mono fun _ _ => by unfold edge; split <;> norm_num)
  exact (le_add_of_nonneg_right (div_nonneg h zero_le_two)).trans (failure_step n k).le

theorem edge_prob (n k j : ℕ) (hj : j ≤ k) :
    avg (n+1+j) (edge k j) = failure n (k+1) / 2^(j+1) := by
  induction j with
  | zero =>
    have ht : (fun t => edge k 0 (true::t)) = fun _ => 0 := by
      funext t
      simp [edge, front]
    have hf : (fun t => edge k 0 (false::t)) = miss (k+1) := by
      funext t
      simp [edge, front, longest, miss]
    rw [Nat.add_zero,avg,ht,hf,avg_const,zero_add,pow_one]
    rfl
  | succ j ih =>
    have ht : (fun t => edge k (j+1) (true::t)) = edge k j := by
      funext t
      simp only [edge,front,longest]
      split_ifs <;> first | rfl | omega
    have hf : (fun t => edge k (j+1) (false::t)) = fun _ => 0 := by
      funext t
      simp [edge, front]
    rw [← Nat.add_assoc, avg, ht, hf, ih (by omega), avg_const, pow_succ _ (j+1)]
    ring

/-- Exact recurrence obtained by counting a run followed by a tail. -/
theorem avoiding_recurrence (n k : ℕ) :
    failure (n+1+k+1) (k+1) + failure n (k+1) / 2^(k+2) =
      failure (n+1+k) (k+1) := by
  rw [← failure_step (n+1+k) k, edge_prob n k k le_rfl, pow_succ _ (k+1)]
  ring

theorem avoid_step (k n : ℕ) (hn : k ≤ n) :
    failure (n+1) (k+1) ≤ failure n (k+1) * exp (-(1 / 2^(k+2))) := by
  have h : failure n (k+1) / 2^(k+1) ≤ avg n (edge k k) := by
    rcases hn.eq_or_lt with hn | hn
    · subst n
      have e : avg k (edge k k) = avg k (atPos 0 k) := by
        apply avg_congr
        intro t ht
        have := front_le t
        have := longest_le t
        simp only [edge, atPos, List.drop_zero]
        split_ifs <;> first | rfl | omega
      rw [e, show avg k (atPos 0 k) = 1 / 2^k by simpa using first_prob k 0]
      exact div_le_div₀ zero_le_one (failure_bounds _ _).2 (by positivity)
        (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
    · obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m+1+k := ⟨n-(k+1),by omega⟩
      subst n
      rw [edge_prob _ _ _ le_rfl]
      exact div_le_div_of_nonneg_right (failure_mono k (by omega : m ≤ m+1+k)) (by positivity)
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1 / 2^(k+2)))) (failure_bounds n (k+1)).1
  refine le_trans ?_ he
  rw [pow_succ _ (k+1)]
  rw [show failure n (k+1) * (-(1 / (2^(k+1)*2)) + 1) = failure n (k+1) - failure n (k+1) / 2^(k+1) / 2 by ring]
  linarith [failure_step n k]

/-- Probability of avoiding k+1 consecutive heads in n flips. -/
theorem avoid_exp (n k : ℕ) :
    failure n (k+1) ≤ exp (- ((↑(n-k) : ℝ) / 2^(k+2))) := by
  by_cases hn : k ≤ n
  · induction n, hn using Nat.le_induction with
    | base => simpa using (failure_bounds k (k+1)).2
    | succ n hn ih =>
      refine (avoid_step k n hn).trans ((mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans ?_)
      rw [← exp_add, Nat.succ_sub hn, Nat.cast_succ]
      exact le_of_eq (congrArg exp (by ring))
  · simpa [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] using (failure_bounds n (k+1)).2

theorem drop_avg (f : Obs) (n j : ℕ) :
    avg (n+j) (fun t => f (t.drop j)) = avg n f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, avg]
    simp only [List.drop_succ_cons, ih]
    ring

private theorem prefix_avg (f : Obs) (n j : ℕ) :
    avg (n+j) (fun t => if j ≤ front t then f (t.drop j) else 0) = avg n f / 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, avg]
    simp only [front,List.drop_succ_cons,Nat.succ_le_succ_iff, (show ¬ j+1 ≤ 0 by omega),
      ↓reduceIte,ih,avg_const,pow_succ]
    ring

theorem drop_le (t : List Bool) (k : ℕ) : longest (t.drop k) ≤ longest t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.drop_succ_cons, longest]
      exact (ih t).trans (le_max_right _ _)

/-- Partition the first m·k flips into m nonoverlapping blocks. -/
theorem disjoint_blocks (m k : ℕ) :
    failure (m*k) k ≤ (1 - 1 / (2:ℝ)^k)^m := by
  induction m with
  | zero => simpa using (failure_bounds 0 k).2
  | succ m ih =>
    rw [Nat.succ_mul, pow_succ]
    have hn : 0 ≤ 1 - 1/(2:ℝ)^k := by
      exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ one_le_two))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hn)
    have h : failure (m*k+k) k + failure (m*k) k / 2^k ≤ failure (m*k) k := by
      unfold failure
      rw [← prefix_avg, ← avg_add]
      refine le_trans ?_ (drop_avg (miss k) (m*k) k).le
      refine avg_mono fun t _ => ?_
      have := drop_le t k
      have := front_le t
      unfold miss
      split_ifs <;> first | omega | norm_num
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith

end
end CLRS.Prob.Streak
