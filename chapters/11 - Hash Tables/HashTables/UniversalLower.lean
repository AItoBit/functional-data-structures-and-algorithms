import HashTables.Universal
import Mathlib.Algebra.Order.Chebyshev

/-! The finite counting lower bound of Exercise 11.3-5. -/
namespace CLRS.HashTables.Universal

open Finset
open scoped BigOperators
variable {U B H : Type*} [Fintype U] [Fintype B] [Fintype H] [DecidableEq B]

private def fiber (f : U → B) (b : B) : ℝ := ((univ.filter fun x => f x = b).card : ℝ)

private theorem fiber_sum (f : U → B) : ∑ b, fiber f b = (Fintype.card U : ℝ) := by
  unfold fiber
  rw [← Nat.cast_sum]
  simp [sum_card_fiberwise_eq_card_filter]

private theorem fiber_square (f : U → B) :
    ∑ x : U, fiber f (f x) = ∑ b, fiber f b ^ 2 := by
  have E := sum_fiberwise_eq_sum_filter (univ : Finset U) (univ : Finset B) f
    (fun x => fiber f (f x))
  have flt : (univ.filter (fun x : U => f x ∈ (univ : Finset B))) = univ := by ext x; simp
  rw [flt] at E
  rw [← E]
  apply sum_congr rfl
  intro b _
  calc
    _ = ∑ x ∈ univ.filter (fun x => f x = b), fiber f b := by
      exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
    _ = _ := by simp [fiber, pow_two]

theorem epsilon_lower_bound [Nonempty U] [Nonempty B] [Nonempty H] [DecidableEq U]
    (hash : H → U → B) {ε : ℝ} (nonneg : 0 ≤ ε) (good : EpsilonUniversal hash ε) :
    1 / (Fintype.card B : ℝ) - 1 / (Fintype.card U : ℝ) ≤ ε := by
  let u := (Fintype.card U : ℝ)
  let b := (Fintype.card B : ℝ)
  let h := (Fintype.card H : ℝ)
  have hu : 0 < u := by dsimp [u]; exact_mod_cast Fintype.card_pos (α := U)
  have hb : 0 < b := by dsimp [b]; exact_mod_cast Fintype.card_pos (α := B)
  have hh : 0 < h := by dsimp [h]; exact_mod_cast Fintype.card_pos (α := H)
  have lo : ∀ s : H, u^2 / b ≤ ∑ x : U, fiber (hash s) (hash s x) := by
    intro s
    rw [fiber_square]
    apply (div_le_iff₀ hb).mpr
    have H := sq_sum_le_card_mul_sum_sq (s := (univ : Finset B)) (f := fiber (hash s))
    rw [fiber_sum] at H
    simpa [u, b, mul_comm] using H
  have hi : ∀ x : U, (totalBucket hash univ x : ℝ) ≤ (1 + u * ε) * h := by
    intro x
    have e : (((univ : Finset U).erase x).card : ℝ) ≤ u := by
      dsimp [u]
      exact_mod_cast (card_le_card (erase_subset x univ))
    exact (present_bucket hash univ x good (mem_univ _)).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_right e nonneg) 1) hh.le)
  have bridge : ∑ s : H, ∑ x : U, fiber (hash s) (hash s x) =
      ∑ x : U, (totalBucket hash univ x : ℝ) := by
    simp only [totalBucket, Nat.cast_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro s _
    unfold fiber bucketLength
    simp [eq_comm]
  have z : h * (u^2 / b) ≤ u * ((1 + u * ε) * h) := by
    calc
      _ = ∑ _s : H, u^2 / b := by simp [h]
      _ ≤ ∑ s : H, ∑ x : U, fiber (hash s) (hash s x) := sum_le_sum fun s _ => lo s
      _ = ∑ x : U, (totalBucket hash univ x : ℝ) := bridge
      _ ≤ ∑ _x : U, (1 + u * ε) * h := sum_le_sum fun x _ => hi x
      _ = _ := by simp [u]
  have a : u^2 / b ≤ u * (1 + u * ε) := by
    apply (mul_le_mul_right hh).mp
    simpa only [mul_assoc, mul_comm h] using z
  have c : u / b ≤ 1 + u * ε := by
    apply (mul_le_mul_left hu).mp
    simpa [pow_two, mul_div_assoc] using a
  change 1 / b - 1 / u ≤ ε
  apply (mul_le_mul_left hu).mp
  rw [mul_sub, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, div_self hu.ne']
  linarith

end CLRS.HashTables.Universal
