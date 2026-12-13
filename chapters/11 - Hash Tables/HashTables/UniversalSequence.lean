import Mathlib.Tactic.Ring
import HashTables.Universal

/-! Corollary 11.4 under a fixed operation tape, chosen independently of
the randomly sampled member of the hash family. -/
namespace CLRS.HashTables.Universal

open Finset
open scoped BigOperators
variable {U B H : Type*} [DecidableEq U] [DecidableEq B] [Fintype H] [Fintype B]

inductive Operation (U : Type*) where
  | insert (key : U)
  | delete (key : U)
  | search (key : U)

def insertions : List (Operation U) → ℕ
  | [] => 0
  | .insert _ :: rest => 1 + insertions rest
  | _ :: rest => insertions rest

/-- Charge one unit for each operation and the full bucket length for
each search. This overcharges a search that stops at an early match. -/
def work (hash : H → U → B) (h : H) (stored : Finset U) : List (Operation U) → ℕ
  | [] => 0
  | .insert x :: rest => 1 + work hash h (insert x stored) rest
  | .delete x :: rest => 1 + work hash h (stored.erase x) rest
  | .search x :: rest => 1 + bucketLength hash stored x h + work hash h stored rest

private theorem bucket_upper (hash : H → U → B) (good : IsUniversal hash)
    (stored : Finset U) (x : U) {L : ℝ}
    (load : (stored.card : ℝ) / Fintype.card B ≤ L) :
    (totalBucket hash stored x : ℝ) ≤ (1 + L) * Fintype.card H := by
  by_cases hx : x ∈ stored
  · have a := present_bucket hash stored x good hx
    have e : (((stored.erase x).card : ℝ) / Fintype.card B) ≤ L := by
      apply le_trans _ load
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast card_le_card (erase_subset x stored)
    have E : (↑(stored.erase x).card : ℝ) * (1 / (Fintype.card B : ℝ)) =
        ↑(stored.erase x).card / (Fintype.card B : ℝ) := by simp [div_eq_mul_inv]
    rw [E] at a
    exact a.trans (by gcongr)
  · have a := missing_bucket hash stored x good hx
    have E : (stored.card : ℝ) * (1 / (Fintype.card B : ℝ)) =
        (stored.card : ℝ) / Fintype.card B := by simp [div_eq_mul_inv]
    rw [E] at a
    exact a.trans (by gcongr; linarith)

omit [Fintype H] [Fintype B] in
theorem work_lower (hash : H → U → B) (h : H) (stored : Finset U)
    (ops : List (Operation U)) : ops.length ≤ work hash h stored ops := by
  induction ops generalizing stored with
  | nil => simp [work]
  | cons op rest ih =>
    cases op with
    | insert x => simpa [work, Nat.add_comm] using Nat.succ_le_succ (ih (insert x stored))
    | delete x => simpa [work, Nat.add_comm] using Nat.succ_le_succ (ih (stored.erase x))
    | search x =>
      simp only [work, List.length_cons]
      have := ih stored
      omega

theorem work_upper [Nonempty B] (hash : H → U → B) (good : IsUniversal hash)
    (stored : Finset U) (ops : List (Operation U)) {L : ℝ} (lpos : 0 ≤ L)
    (load : (stored.card + insertions ops : ℝ) / Fintype.card B ≤ L) :
    ∑ h : H, (work hash h stored ops : ℝ) ≤
      ops.length * (2 + L) * Fintype.card H := by
  have Bpos : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have nonneg : (0 : ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
  induction ops generalizing stored with
  | nil => simp [work]
  | cons op rest ih =>
    have step {t : Finset U} (ok : t.card + insertions rest ≤ stored.card + insertions (op::rest)) :
        ∑ h : H, (work hash h t rest : ℝ) ≤ rest.length * (2 + L) * Fintype.card H := by
      apply ih t
      apply (div_le_div_of_nonneg_right _ Bpos.le).trans load
      exact_mod_cast ok
    cases op with
    | insert x =>
      have s := step (t := insert x stored) (by
        have := card_insert_le x stored
        simp only [insertions]
        omega)
      simp only [List.length_cons, work, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const,
        card_univ, nsmul_eq_mul, mul_one]
      calc
        _ ≤ Fintype.card H + rest.length * (2 + L) * Fintype.card H := by gcongr
        _ ≤ _ := by nlinarith
    | delete x =>
      have s := step (t := stored.erase x) (by
        have := card_le_card (erase_subset x stored)
        simp only [insertions]
        omega)
      simp only [List.length_cons, work, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const,
        card_univ, nsmul_eq_mul, mul_one]
      calc
        _ ≤ Fintype.card H + rest.length * (2 + L) * Fintype.card H := by gcongr
        _ ≤ _ := by nlinarith
    | search x =>
      have s := step (t := stored) (by rfl)
      have ld : (stored.card : ℝ) / Fintype.card B ≤ L := by
        apply (div_le_div_of_nonneg_right _ Bpos.le).trans load
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      have bucket := bucket_upper hash good stored x ld
      rw [totalBucket, Nat.cast_sum] at bucket
      simp only [List.length_cons, work, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const,
        card_univ, nsmul_eq_mul, mul_one]
      calc
        _ ≤ Fintype.card H + (1 + L) * Fintype.card H +
            rest.length * (2 + L) * Fintype.card H := by gcongr
        _ = _ := by ring

theorem expected_sequence [Nonempty B] [Nonempty H] (hash : H → U → B)
    (good : IsUniversal hash) (ops : List (Operation U)) {L : ℝ} (lpos : 0 ≤ L)
    (load : (insertions ops : ℝ) / Fintype.card B ≤ L) :
    ops.length ≤ (∑ h : H, (work hash h ∅ ops : ℝ)) / Fintype.card H ∧
    (∑ h : H, (work hash h ∅ ops : ℝ)) / Fintype.card H ≤ ops.length * (2 + L) := by
  have Hpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  constructor
  · apply (le_div_iff₀ Hpos).mpr
    calc
      _ = ∑ _h : H, (ops.length : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun h _ => by exact_mod_cast work_lower hash h ∅ ops
  · apply (div_le_iff₀ Hpos).mpr
    exact work_upper hash good ∅ ops lpos (by simpa using load)

end CLRS.HashTables.Universal
