import Prob.Birthday

/-! # Exercises 5.4-1 and 5.4-4. Fixed dates and triple birthdays

Each result counts words in the full product space. An exact computation at
two consecutive sizes suffices because deleting a letter preserves each
avoidance condition. -/

namespace CLRS.Prob.Birthday
open Finset
noncomputable section
variable {n k : ℕ}

def hits (w : Word n k) (d : Fin n) : ℕ := ∑ i, if w i = d then 1 else 0

theorem hits_cons (x : Fin n) (w : Word n k) (d : Fin n) :
    hits (Fin.cons x w : Word n (k+1)) d = (if x = d then 1 else 0) + hits w d := by
  simp only [hits, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def avoid (P : ∀ k, Word n k → Prop) [∀ k, DecidablePred (P k)] (k : ℕ) : ℝ :=
  ((∑ w : Word n k, if P k w then 1 else 0 : ℕ) : ℝ) / (n:ℝ)^k

theorem avoid_antitone (hn : 0 < n) (P : ∀ k, Word n k → Prop)
    [∀ k, DecidablePred (P k)]
    (h : ∀ k x (w : Word n k), P (k+1) (Fin.cons x w) → P k w) :
    Antitone (avoid P) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have step : (∑ w : Word n (k+1), if P (k+1) w then 1 else 0 : ℕ) ≤
      n * (∑ w : Word n k, if P k w then 1 else 0 : ℕ) := by
    rw [first_letter]
    have eq : n * (∑ w : Word n k, if P k w then 1 else 0 : ℕ) =
        ∑ _ : Fin n, ∑ w : Word n k, if P k w then 1 else 0 := by simp
    rw [eq]
    refine sum_le_sum fun x _ => sum_le_sum fun w _ => ?_
    by_cases hw : P (k+1) (Fin.cons x w)
    · simp [hw, h k x w hw]
    · simp [hw]
  rw [avoid, avoid, pow_succ']
  conv_rhs => rw [← mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr step

/-- The complementary event for a particular birthday and a given cap. -/
def fixed (d : Fin n) (r : ℕ) :=
  avoid (n:=n) (fun _ w => hits w d ≤ r)

theorem fixed_antitone (d : Fin n) (r : ℕ) : Antitone (fixed d r) := by
  apply avoid_antitone (Nat.zero_lt_of_lt d.isLt)
  intro k x w h
  simp only [hits_cons] at h
  omega

def atMost (d : Fin n) (r k : ℕ) : ℕ :=
  ∑ w : Word n k, if hits w d ≤ r then 1 else 0

theorem fixed_zero (d : Fin n) (k : ℕ) :
    atMost d 0 k = (n-1)^k := by
  induction k with
  | zero => simp [atMost,hits]
  | succ k ih =>
    rw [atMost, first_letter]
    calc
      _ = ∑ x : Fin n, if x ≠ d then atMost d 0 k else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x = d <;> simp [hits_cons,hx,atMost]
      _ = (n-1)^(k+1) := by
        rw [← sum_filter, sum_const, smul_eq_mul, ih, pow_succ']
        congr 1
        rw [filter_ne', card_erase_of_mem (mem_univ _)]
        simp

theorem fixed_one_step (d : Fin n) (k : ℕ) :
    atMost d 1 (k+1) = (n-1) * atMost d 1 k + atMost d 0 k := by
  rw [atMost, first_letter]
  calc
    _ = ∑ x : Fin n, ((if x ≠ d then atMost d 1 k else 0) +
        (if x = d then atMost d 0 k else 0)) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x = d
      · simp [hx, hits_cons, atMost, show ∀ a : ℕ, 1+a ≤ 1 ↔ a ≤ 0 from fun _ => by omega]
      · simp [hx, hits_cons, atMost]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, sum_ite_eq']
      rw [filter_ne', card_erase_of_mem (mem_univ _)]
      simp

theorem fixed_one (d : Fin n) (k : ℕ) :
    atMost d 1 k = (n-1)^k + k * (n-1)^(k-1) := by
  induction k with
  | zero => simp [atMost,hits]
  | succ k ih =>
    rw [fixed_one_step, fixed_zero, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel,pow_succ (n-1) (k+1),pow_succ (n-1) k]
      ring

/-- Count other people, excluding the observer. -/
theorem my_birthday (d : Fin 365) (k : ℕ) : 1/2 ≤ 1 - fixed d 0 k ↔ 253 ≤ k := by
  have eq (m : ℕ) : fixed d 0 m = (((365-1)^m : ℕ) : ℝ) / (365 : ℕ)^m := by
    change (↑(atMost d 0 m) : ℝ) / _ = _
    rw [fixed_zero]
  exact (half_check (n:=365) (m:=252) (by decide) _ (fixed_antitone d 0)
    (eq _) (eq _) (by decide +kernel)).1

/-- The probability of at least two people on July 4 first exceeds 1/2 at 613. -/
theorem july_fourth (d : Fin 365) (k : ℕ) : 1/2 < 1 - fixed d 1 k ↔ 613 ≤ k := by
  have eq (m : ℕ) :
      fixed d 1 m = (↑((365-1)^m + m*(365-1)^(m-1) : ℕ) : ℝ) / ((365:ℕ):ℝ)^m := by
    change (↑(atMost d 1 m) : ℝ) / _ = _
    rw [fixed_one]
  exact (half_check (n:=365) (m:=612) (by decide) _ (fixed_antitone d 1)
    (eq _) (eq _) (by decide +kernel)).2

end
end CLRS.Prob.Birthday
