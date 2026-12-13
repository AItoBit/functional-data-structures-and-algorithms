import Prob.Birthday

/-! # Exercise 5.4-2. Tosses up to and including the first collision

Every stopped history is an injective word followed by a letter in its
image. These disjoint events have total mass one after at most n+1 tosses.
Summation by parts gives an exact expectation for every positive bin count. -/

namespace CLRS.Prob.Birthday
open Finset
noncomputable section
variable {n k : ℕ}

def stopped (n k : ℕ) : ℕ :=
  ∑ w : Word n k, if Function.Injective w then
    ∑ d : Fin n, if d ∈ univ.image w then 1 else 0
  else 0

def firstHit (n k : ℕ) : ℝ := (stopped n k : ℝ) / (n:ℝ)^(k+1)

theorem stopped_eq (n k : ℕ) : stopped n k = n.descFactorial k * k := by
  rw [← injection_count, Fintype.card_subtype, card_filter, sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases hw : Function.Injective w
  · rw [if_pos hw, if_pos hw, one_mul, ← sum_filter]
    simp [card_image_of_injective _ hw]
  · simp [hw]

theorem firstHit_eq (hn : 0 < n) (k : ℕ) :
    firstHit n k = distinct n k - distinct n (k+1) := by
  rw [firstHit,stopped_eq,distinct_step,distinct_eq]
  by_cases hk : k ≤ n
  · rw [Nat.cast_mul,Nat.cast_sub hk,pow_succ]
    field_simp
    ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hk)]

theorem firstHit_nonneg (n k : ℕ) : 0 ≤ firstHit n k := by unfold firstHit; positivity

theorem firstHit_total (hn : 0 < n) : ∑ k ∈ range (n+1), firstHit n k = 1 := by
  simp_rw [firstHit_eq hn]
  rw [sum_range_sub',distinct_zero,impossible (Nat.lt_succ_self _),sub_zero]

def expectation (n : ℕ) : ℝ := ∑ k ∈ range (n+1), ((k:ℝ)+1) * firstHit n k

theorem expectation_eq (hn : 0 < n) :
    expectation n = ∑ k ∈ range (n+1), (n.descFactorial k : ℝ) / (n:ℝ)^k := by
  let g (i : ℕ) := (i:ℝ) * distinct n i
  have step (i : ℕ) : ((i:ℝ)+1) * firstHit n i =
      (n.descFactorial i : ℝ) / (n:ℝ)^i + (g i - g (i+1)) := by
    rw [firstHit_eq hn, ← distinct_eq]
    unfold g
    push_cast
    ring
  unfold expectation
  simp_rw [step]
  rw [sum_add_distrib, sum_range_sub']
  simp [g, impossible (Nat.lt_succ_self n)]

end
end CLRS.Prob.Birthday
