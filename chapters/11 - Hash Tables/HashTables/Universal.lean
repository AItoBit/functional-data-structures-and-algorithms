import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Pairwise universality, its collision lower bound, and the expected bucket length. -/
namespace CLRS.HashTables.Universal

open Finset
open scoped BigOperators

section Definitions

variable {U B H : Type*} [Fintype H] [DecidableEq B]

def collisions (hash : H → U → B) (x y : U) : ℕ :=
  (univ.filter fun h => hash h x = hash h y).card

def EpsilonUniversal (hash : H → U → B) (ε : ℝ) : Prop :=
  ∀ x y, x ≠ y → (collisions hash x y : ℝ) ≤ ε * Fintype.card H

def IsUniversal [Fintype B] (hash : H → U → B) : Prop :=
  EpsilonUniversal hash (1 / (Fintype.card B : ℝ))

end Definitions

section Bucket

variable {U B H : Type*} [Fintype H] [DecidableEq B] [DecidableEq U]

def bucketLength (hash : H → U → B) (stored : Finset U) (x : U) (h : H) : ℕ :=
  (stored.filter fun y => hash h x = hash h y).card

def totalBucket (hash : H → U → B) (stored : Finset U) (x : U) : ℕ :=
  ∑ h, bucketLength hash stored x h

omit [DecidableEq U] in
theorem totalBucket_eq (hash : H → U → B) (stored : Finset U) (x : U) :
    totalBucket hash stored x = ∑ y ∈ stored, collisions hash x y := by
  unfold totalBucket bucketLength collisions
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

omit [DecidableEq U] in
theorem missing_bucket (hash : H → U → B) (stored : Finset U) (x : U) {ε : ℝ}
    (good : EpsilonUniversal hash ε) (absent : x ∉ stored) :
    (totalBucket hash stored x : ℝ) ≤ stored.card * ε * Fintype.card H := by
  rw [totalBucket_eq, Nat.cast_sum]
  calc
    _ ≤ ∑ y ∈ stored, ε * (Fintype.card H : ℝ) :=
      sum_le_sum fun y hy => good x y fun e => absent (e ▸ hy)
    _ = _ := by simp [mul_assoc]

theorem present_bucket (hash : H → U → B) (stored : Finset U) (x : U) {ε : ℝ}
    (good : EpsilonUniversal hash ε) (present : x ∈ stored) :
    (totalBucket hash stored x : ℝ) ≤
      (1 + ((stored.erase x).card : ℝ) * ε) * Fintype.card H := by
  have split : insert x (stored.erase x) = stored := insert_erase present
  have equal : totalBucket hash stored x = Fintype.card H + totalBucket hash (stored.erase x) x := by
    rw [totalBucket_eq, totalBucket_eq hash (stored.erase x)]
    conv_lhs => rw [← split, sum_insert (not_mem_erase x stored)]
    simp [collisions]
  rw [equal, Nat.cast_add, add_mul, one_mul]
  exact add_le_add_left (missing_bucket hash (stored.erase x) x good (not_mem_erase x stored)) _

omit [DecidableEq U] in
theorem expected_missing [Nonempty H] [Fintype B] (hash : H → U → B)
    (stored : Finset U) (x : U) (good : IsUniversal hash) (absent : x ∉ stored) :
    (totalBucket hash stored x : ℝ) / Fintype.card H ≤
      (stored.card : ℝ) / Fintype.card B := by
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=H))).mpr
  simpa [div_eq_mul_inv] using missing_bucket hash stored x good absent

theorem expected_present [Nonempty H] [Fintype B] (hash : H → U → B)
    (stored : Finset U) (x : U) (good : IsUniversal hash) (present : x ∈ stored) :
    (totalBucket hash stored x : ℝ) / Fintype.card H ≤
      1 + ((stored.erase x).card : ℝ) / Fintype.card B := by
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=H))).mpr
  simpa [div_eq_mul_inv] using present_bucket hash stored x good present

end Bucket

end CLRS.HashTables.Universal
