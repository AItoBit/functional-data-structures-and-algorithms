import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace CLRS.HashTables.Probes

/-- The probability that the first `k` probes all hit occupied slots when
the ordered probe prefix is sampled uniformly without replacement. -/
noncomputable def occupiedPrefix (m n k : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) / (m.descFactorial k : ℝ)

/-- The successful prefixes are precisely the injective maps into the
occupied part of the table. The choice of occupied addresses is arbitrary. -/
noncomputable def prefixEquiv (slots : Fin n ↪ Fin m) (k : ℕ) :
    (Fin k ↪ Fin n) ≃ {p : Fin k ↪ Fin m // ∀ j, p j ∈ Set.range slots} where
  toFun p := ⟨p.trans slots, fun j => ⟨p j, rfl⟩⟩
  invFun p :=
    let e := Equiv.ofInjective slots slots.injective
    { toFun := fun j => e.symm ⟨p.val j, p.property j⟩
      inj' := fun a b h => p.val.injective
        (congrArg Subtype.val (e.symm.injective h)) }
  left_inv p := by
    apply Function.Embedding.ext
    intro j
    exact (Equiv.ofInjective slots slots.injective).symm_apply_apply (p j)
  right_inv p := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    exact congrArg Subtype.val
      ((Equiv.ofInjective slots slots.injective).apply_symm_apply ⟨p.val j, p.property j⟩)

theorem occupiedPrefix_card (slots : Fin n ↪ Fin m) (k : ℕ) :
    occupiedPrefix m n k =
      (Fintype.card {p : Fin k ↪ Fin m // ∀ j, p j ∈ Set.range slots} : ℝ) /
        (Fintype.card (Fin k ↪ Fin m) : ℝ) := by
  rw [← Fintype.card_congr (prefixEquiv slots k)]
  simp [occupiedPrefix, Fintype.card_embedding_eq]

theorem occupiedPrefix_nonneg (m n k : ℕ) : 0 ≤ occupiedPrefix m n k := by
  unfold occupiedPrefix
  positivity

theorem occupiedPrefix_too_long (h : n < k) : occupiedPrefix m n k = 0 := by
  simp [occupiedPrefix, Nat.descFactorial_of_lt h]

theorem occupiedPrefix_step (m n k : ℕ) (h : k < m) :
    occupiedPrefix m n (k+1) =
      occupiedPrefix m n k * ((n-k : ℕ) : ℝ) / ((m-k : ℕ) : ℝ) := by
  have hm : (m.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast fun hx => (Nat.not_lt_of_ge h.le) (Nat.descFactorial_eq_zero_iff_lt.mp hx)
  have hk : ((m-k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt h)
  simp only [occupiedPrefix, Nat.descFactorial_succ, Nat.cast_mul]
  field_simp
  ring

theorem remaining_ratio (h : n ≤ m) (hk : k < m) :
    ((n-k : ℕ) : ℝ) / ((m-k : ℕ) : ℝ) ≤ (n : ℝ) / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm' : (0 : ℝ) < ((m-k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  by_cases hn : k ≤ n
  · rw [div_le_div_iff₀ hm' hm, Nat.cast_sub hn, Nat.cast_sub hk.le]
    have hn' : (n : ℝ) ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hn' (show (0 : ℝ) ≤ k by positivity)
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
    simpa using (div_nonneg (by positivity) (by positivity) : 0 ≤ (n : ℝ) / m)

theorem occupiedPrefix_geometric (h : n ≤ m) (k : ℕ) :
    occupiedPrefix m n k ≤ ((n : ℝ) / m) ^ k := by
  induction k with
  | zero => simp [occupiedPrefix]
  | succ k ih =>
    by_cases hk : k < m
    · rw [occupiedPrefix_step m n k hk, mul_div_assoc, pow_succ]
      exact mul_le_mul ih (remaining_ratio h hk) (by positivity) (by positivity)
    · rw [occupiedPrefix_too_long (by omega : n < k+1)]
      positivity

/-- Tail-sum expectation for the first empty slot. The term with index `k`
is the probability of requiring strictly more than `k` probes. -/
noncomputable def meanUnsuccessful (m n : ℕ) : ℝ :=
  ∑ k ∈ range m, occupiedPrefix m n k

theorem meanUnsuccessful_bound (h : n < m) :
    meanUnsuccessful m n ≤ 1 / (1 - (n : ℝ) / m) := by
  let a := (n : ℝ) / m
  have ha : a < 1 := (div_lt_one (by exact_mod_cast (show 0 < m by omega))).mpr
    (by exact_mod_cast h)
  calc
    meanUnsuccessful m n ≤ ∑ k ∈ range m, a ^ k :=
      sum_le_sum (fun k _ => occupiedPrefix_geometric h.le k)
    _ ≤ 1 / (1-a) := by
      simpa only [Nat.Ico_zero_eq_range, pow_zero] using
        (geom_sum_Ico_le_of_lt_one (x := a) (by dsimp [a]; positivity) ha (m := 0) (n := m))

/-- An insertion uses the same probe count as an unsuccessful lookup. -/
noncomputable abbrev meanInsertion := meanUnsuccessful

theorem meanInsertion_bound (h : n < m) :
    meanInsertion m n ≤ 1 / (1 - (n : ℝ) / m) := meanUnsuccessful_bound h

/-- Mean successful probes when the query key is uniform among the `n`
inserted keys. With no deletions a later lookup repeats the insertion probes. -/
noncomputable def meanSuccessful (m n : ℕ) : ℝ :=
  (∑ i ∈ range n, meanInsertion m i) / n

private theorem inv_le_log_sub (x : ℝ) (hx : 1 < x) :
    1/x ≤ Real.log x - Real.log (x-1) := by
  have hp : 0 < (x-1)/x := div_pos (by linarith) (by linarith)
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (by linarith) (by linarith)] at hl
  have h₁ : (x-1)/x - 1 = -(1/x) := by field_simp
  linarith

theorem sum_insertion_bound (h : n < m) :
    (∑ i ∈ range n, meanInsertion m i) ≤ (m : ℝ) * (Real.log m - Real.log ((m : ℝ)-n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h' : n < m := by omega
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmn : (1:ℝ) < (m:ℝ)-n := by
      have hh : (↑(n+1) : ℝ) < m := by exact_mod_cast h
      push_cast at hh
      linarith
    have hr : 1 / (1 - (n : ℝ) / m) = (m : ℝ) * (1 / ((m : ℝ) - n)) := by
      field_simp
    have h₁ := (meanInsertion_bound h').trans_eq hr
    have h₂ := mul_le_mul_of_nonneg_left (inv_le_log_sub ((m:ℝ)-n) hmn) hm.le
    have h₃ := ih h'
    have h₄ : (m : ℝ) - (↑(n+1) : ℝ) = (m:ℝ)-n-1 := by push_cast; ring
    rw [h₄]
    linarith

noncomputable def missBound (a : ℝ) := 1 / (1-a)
noncomputable def hitBound (a : ℝ) := (1/a) * Real.log (1/(1-a))

theorem meanSuccessful_bound (hn : 0 < n) (h : n < m) :
    meanSuccessful m n ≤ hitBound ((n : ℝ) / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (n : ℝ) < m := by exact_mod_cast h
  have hr : 1 / (1 - (n : ℝ) / m) = (m : ℝ) / ((m : ℝ)-n) := by
    field_simp
  rw [meanSuccessful, hitBound, hr, Real.log_div hm.ne' (sub_pos.mpr hmn).ne']
  have h₁ : 1 / ((n : ℝ)/m) = (m : ℝ)/n := by field_simp
  rw [h₁, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (sum_insertion_bound h) hn'.le

theorem exercise_three_quarters {m n : ℕ} (h : (n : ℝ) / m = 3/4) (hn : 0 < n) (hm : n < m) :
    meanUnsuccessful m n ≤ 4 ∧ meanSuccessful m n ≤ (4/3)*Real.log 4 := by
  constructor
  · exact (meanUnsuccessful_bound hm).trans_eq (by rw [h]; norm_num)
  · have hb := meanSuccessful_bound hn hm
    rw [h, hitBound] at hb
    norm_num at hb ⊢
    exact hb

theorem exercise_seven_eighths {m n : ℕ} (h : (n : ℝ) / m = 7/8) (hn : 0 < n) (hm : n < m) :
    meanUnsuccessful m n ≤ 8 ∧ meanSuccessful m n ≤ (8/7)*Real.log 8 := by
  constructor
  · exact (meanUnsuccessful_bound hm).trans_eq (by rw [h]; norm_num)
  · have hb := meanSuccessful_bound hn hm
    rw [h, hitBound] at hb
    norm_num at hb ⊢
    exact hb

end CLRS.HashTables.Probes
