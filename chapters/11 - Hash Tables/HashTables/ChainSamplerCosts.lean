import HashTables.ChainSampling

/-! Exact work of the finite-tape implementation of uniform chain sampling. -/
namespace CLRS.HashTables.Chaining

open Finset
open scoped BigOperators

variable {α : Type*}

theorem tapeSum_add [Fintype γ] (t : ℕ) (f g : List γ → ℕ) :
    tapeSum t (fun tape => f tape + g tape) = tapeSum t f + tapeSum t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [tapeSum, ih, sum_add_distrib]

/-- Every sample is charged once until the first acceptance or exhaustion.
After acceptance only the returned chain is traversed, in at most L visits. -/
def attempted {m L : ℕ} (T : Table (Fin m) α) : List (Attempt m L) → ℕ
  | [] => 0
  | a :: tape => 1 + if (drawIndex T a).isSome then 0 else attempted T tape

def totalAttempts {m L : ℕ} (T : Table (Fin m) α) (t : ℕ) : ℕ :=
  tapeSum t (@attempted α m L T)

theorem rejected_count {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) :
    (univ.filter fun a : Attempt m L => ¬ (drawIndex T a).isSome).card =
      m * L - elements T := by
  have H := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Attempt m L)))
    (fun a => (drawIndex T a).isSome = true)
  simp only [accepted_count T hL, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at H
  exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ H)

theorem totalAttempts_succ {m L : ℕ} (T : Table (Fin m) α)
    (hL : ∀ j, (T j).length ≤ L) (t : ℕ) :
    totalAttempts (L:=L) T (t+1) =
      (m * L)^(t+1) + (m * L - elements T) * totalAttempts (L:=L) T t := by
  have eq (a : Attempt m L) :
      tapeSum t (fun tape => attempted T (a :: tape)) =
        (m * L)^t + if (drawIndex T a).isSome then 0 else totalAttempts (L:=L) T t := by
    simp only [attempted, tapeSum_add, tapeSum_const, Fintype.card_prod, Fintype.card_fin, mul_one]
    cases ha : drawIndex T a <;> simp [ha, totalAttempts, tapeSum_const]
  have failSum : (∑ a : Attempt m L,
      if (drawIndex T a).isSome then 0 else totalAttempts (L:=L) T t) =
       (m*L-elements T)*totalAttempts (L:=L) T t := by
    calc
      _ = ∑ _a ∈ (univ.filter fun a : Attempt m L => ¬ (drawIndex T a).isSome),
            totalAttempts (L:=L) T t := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a _
        cases ha : drawIndex T a <;> simp [ha]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, rejected_count T hL]
        rfl
  change (∑ a : Attempt m L, tapeSum t (fun tape => attempted T (a :: tape))) = _
  rw [sum_congr rfl (fun a _ => eq a), sum_add_distrib, failSum, sum_const,
    card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, pow_succ']
  rfl

def actualAttemptsMean {m L : ℕ} (T : Table (Fin m) α) (t : ℕ) : ℚ :=
  (totalAttempts (L:=L) T t : ℚ) / ((m : ℚ)*L)^t

theorem actual_attempts_mean {m L : ℕ} (T : Table (Fin m) α) (hL : ∀ j, (T j).length ≤ L)
    (hm : 0 < m) (hLp : 0 < L) (t : ℕ) :
    actualAttemptsMean (L:=L) T t = attemptsMean (1 - (elements T : ℚ) / ((m : ℚ)*L)) t := by
  have pos : (0 : ℚ) < (m : ℚ) * L := by positivity
  have cap : elements T ≤ m*L := by
    rw [← accepted_count T hL]
    simpa using card_filter_le (univ : Finset (Attempt m L)) (fun a => (drawIndex T a).isSome)
  induction t with
  | zero => simp [actualAttemptsMean, totalAttempts, tapeSum, attempted, attemptsMean]
  | succ t ih =>
    rw [actualAttemptsMean, totalAttempts_succ T hL, attemptsMean,
      ← ih, actualAttemptsMean]
    push_cast [Nat.cast_sub cap]
    rw [pow_succ]
    field_simp [pos.ne', pow_ne_zero t pos.ne']
    ring

theorem sampling_work_bound {m L : ℕ} (T : Table (Fin m) α) (hL : ∀ j, (T j).length ≤ L)
    (hm : 0 < m) (hLp : 0 < L) (hne : 0 < elements T) (t : ℕ) :
    actualAttemptsMean (L:=L) T t + L ≤ (L : ℚ) * (1 + (m : ℚ) / elements T) := by
  rw [actual_attempts_mean T hL hm hLp]
  apply expected_work_bound hm hLp hne _ t
  rw [← accepted_count T hL]
  simpa using card_filter_le (univ : Finset (Attempt m L)) (fun a => (drawIndex T a).isSome)

end CLRS.HashTables.Chaining
