import Prob.OnlineBounds

/-! # Exact integer choice of the on-line hiring threshold

A backward scan accumulates the harmonic tail as a rational number.
The sign of the first difference determines when to stop. Ties are
resolved in favor of a shorter observation phase. -/

namespace CLRS.Prob.Online
open Finset

def tailSum (k n : ℕ) : ℚ := ∑ j ∈ Ico k n, 1 / (j:ℚ)

def backward : ℕ → ℚ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | k+2, s =>
    let t := s + 1 / (k+2:ℚ)
    if 1 < t then k+2 else backward (k+1) t

def exactCutoff (n : ℕ) := backward (n-1) 0

variable {k n i j : ℕ}

theorem tail_step (h : i < n) :
    tailSum i n = tailSum (i+1) n + 1 / (i:ℚ) := by
  rw [tailSum,tailSum,sum_eq_sum_Ico_succ_bot h,add_comm]

theorem backward_spec (hi : 1 ≤ i) (hin : i < n) (hs : tailSum (i+1) n ≤ 1) :
    let k := backward i (tailSum (i+1) n)
    (0 < k ∧ k ≤ i) ∧ tailSum (k+1) n ≤ 1 ∧ (k = 1 ∨ 1 < tailSum k n) := by
  induction i,hi using Nat.le_induction with
  | base => exact ⟨⟨Nat.one_pos,le_rfl⟩,hs,Or.inl rfl⟩
  | succ i hi ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have h := tail_step hin
    rw [Nat.cast_succ,Nat.cast_succ] at h
    rw [show (m:ℚ)+1+1 = m+2 by ring] at h
    simp only [backward]
    rw [← h]
    split
    · next ht => exact ⟨⟨by omega,le_rfl⟩,hs,Or.inr ht⟩
    · next ht =>
      obtain ⟨⟨hp,hl⟩,h1,h2⟩ := ih (by omega) (le_of_not_gt ht)
      exact ⟨⟨hp,hl.trans (Nat.le_succ _)⟩,h1,h2⟩

theorem exactCutoff_spec (hn : 1 < n) :
    (0 < exactCutoff n ∧ exactCutoff n < n) ∧
    tailSum (exactCutoff n + 1) n ≤ 1 ∧
    (exactCutoff n = 1 ∨ 1 < tailSum (exactCutoff n) n) := by
  have he : tailSum (n-1+1) n = 0 := by simp [tailSum,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hs := backward_spec (i:=n-1) (n:=n) (by omega) (by omega) (by rw [he]; norm_num)
  rw [he] at hs
  obtain ⟨⟨hp,hl⟩,h1,h2⟩ := hs
  exact ⟨⟨hp,hl.trans_lt (by omega)⟩,h1,h2⟩

theorem tail_mono (h : i ≤ j) : tailSum j n ≤ tailSum i n := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  exact mem_Ico.mpr ⟨h.trans hl,hu⟩

theorem difference (hk : 0 < k) (h : k < n) :
    formula n (k+1) - formula n k = ((tailSum (k+1) n:ℝ) - 1) / n := by
  simp [increment hk h, tailSum]

theorem before (hn : 1 < n) (hi : 0 < i) (h : i < exactCutoff n) :
    formula n i < formula n (i+1) := by
  obtain ⟨⟨_,hk⟩,_,ht⟩ := exactCutoff_spec hn
  have e : (1:ℚ) < tailSum (i+1) n := by
    rcases ht with e | e
    · omega
    · exact lt_of_lt_of_le e (tail_mono h)
  apply sub_pos.mp
  rw [difference hi (h.trans hk)]
  exact div_pos (sub_pos.mpr (by exact_mod_cast e)) (by positivity)

theorem after (hn : 1 < n) (h : exactCutoff n ≤ i) (hin : i < n) :
    formula n (i+1) ≤ formula n i := by
  obtain ⟨⟨hk,_⟩,ht,_⟩ := exactCutoff_spec hn
  have e := (tail_mono (Nat.succ_le_succ h)).trans ht
  apply sub_nonpos.mp
  rw [difference (hk.trans_le h) hin]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast e)) (by positivity)

/-- The scan maximizes the exact finite-n success probability over all
admissible integer thresholds. -/
theorem exact_optimal (hi : 0 < i) (hin : i < n) :
    formula n i ≤ formula n (exactCutoff n) := by
  have hn : 1 < n := by omega
  rcases le_total i (exactCutoff n) with h | h
  · suffices ∀ j, i ≤ j → j ≤ exactCutoff n → formula n i ≤ formula n j from
      this _ h le_rfl
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro e
      exact (ih (by omega)).trans (before hn (hi.trans_le hj) e).le
  · induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hp := (exactCutoff_spec hn).1.1
      exact (after hn hj (by omega)).trans (ih (by omega) (by omega))

theorem exact_probability [NeZero n] (hi : 0 < i) (hin : i < n) :
    probability n i ≤ probability n (exactCutoff n) := by
  obtain ⟨hp,hl⟩ := (exactCutoff_spec (n:=n) (by omega)).1
  rw [probability_eq hi hin,probability_eq hp hl]
  exact exact_optimal hi hin

theorem exact_value (hn : 1 < n) : formula n (exactCutoff n) = formula n (optimum n) := by
  obtain ⟨hp,hl⟩ := (exactCutoff_spec hn).1
  obtain ⟨⟨hi,hin⟩,hm⟩ := optimum_spec hn
  exact le_antisymm (hm _ hp hl) (exact_optimal hi hin)

end CLRS.Prob.Online
