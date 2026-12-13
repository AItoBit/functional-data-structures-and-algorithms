import Linear.LowerExercises
import Mathlib.Data.Fintype.Pi

namespace CLRS.Linear.Lower
open Finset Real
variable {c k : ℕ}

/-- An independent order within every block gives a single order
of all the positions, with ranks staying in their own blocks. -/
def blockOrder (ρ : Fin c → Order k) : Order (c*k) :=
  ((finProdFinEquiv.symm).trans (Equiv.prodCongrRight fun i : Fin c => ρ i)).trans
    finProdFinEquiv


theorem blockOrder_apply (ρ : Fin c → Order k) (i : Fin c) (j : Fin k) :
    blockOrder ρ (finProdFinEquiv (i,j)) = finProdFinEquiv (i,ρ i j) := by
  simp [blockOrder,Equiv.prodCongrRight_apply]

theorem blockOrder_injective : Function.Injective (blockOrder (c:=c) (k:=k)) := by
  intro a b e
  funext i
  ext j
  have E := congrArg (fun p : Order (c*k) => p (finProdFinEquiv (i,j))) e
  change blockOrder a (finProdFinEquiv (i,j)) = blockOrder b (finProdFinEquiv (i,j)) at E
  rw [blockOrder_apply,blockOrder_apply] at E
  have hh := finProdFinEquiv.injective E
  exact congrArg (fun x : Fin c × Fin k => x.2.val) hh

/-- Block identities can be read directly from the first product coordinate. -/
theorem rank_block (ρ : Fin c → Order k) (i : Fin c) (j : Fin k) :
    (blockOrder ρ).symm (finProdFinEquiv (i,j)) = finProdFinEquiv (i,(ρ i).symm j) := by
  apply (blockOrder ρ).injective
  simp [blockOrder_apply]

theorem block_cardinal_bound (D : Tree (c*k)) (h : ℕ)
    (correct : ∀ ρ : Fin c → Order k, Monotone (input (blockOrder ρ) ∘ (eval (input (blockOrder ρ)) D).1))
    (bounds : ∀ ρ : Fin c → Order k, (eval (input (blockOrder ρ)) D).2 ≤ h) :
    k.factorial^c ≤ 2^h := by
  classical
  let S := (univ : Finset (Fin c → Order k)).image blockOrder
  have h₁ (x : Order (c*k)) (hx : x ∈ S) : Monotone (input x ∘ (eval (input x) D).1) := by
    obtain ⟨ρ,_,rfl⟩ := mem_image.mp hx
    exact correct ρ
  have h₂ (x : Order (c*k)) (hx : x ∈ S) : (eval (input x) D).2 ≤ h := by
    obtain ⟨ρ,_,rfl⟩ := mem_image.mp hx
    exact bounds ρ
  simpa [S,card_image_of_injective _ blockOrder_injective,Fintype.card_fun,Order,Fintype.card_perm]
    using restricted_capacity S h h₁ h₂

theorem factorial_small_and_large (k : ℕ) (hk : 0 < k) :
    (k:ℝ)*logb 2 k ≤ 9 * logb 2 k.factorial := by
  have hf : 0 ≤ logb 2 (k.factorial:ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast k.factorial_pos)
  by_cases h : 9 ≤ k
  · have H := information k h
    linarith
  · have E : (k:ℝ) ≤ k.factorial := by exact_mod_cast k.self_le_factorial
    have H := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) E
    have K : (k:ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans (mul_le_mul_of_nonneg_right K hf)

theorem block_lower (D : Tree (c*k)) (h : ℕ) (hk : 0 < k)
    (correct : ∀ ρ : Fin c → Order k, Monotone (input (blockOrder ρ) ∘ (eval (input (blockOrder ρ)) D).1))
    (bounds : ∀ ρ : Fin c → Order k, (eval (input (blockOrder ρ)) D).2 ≤ h) :
    ((c*k:ℕ):ℝ)*logb 2 k ≤ 9*(h:ℝ) := by
  have E : (k.factorial:ℝ)^c ≤ (2:ℝ)^h := by exact_mod_cast block_cardinal_bound D h correct bounds
  have H := logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) E
  rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num),mul_one] at H
  have G := mul_le_mul_of_nonneg_left (factorial_small_and_large k hk) (show (0:ℝ) ≤ c by positivity)
  push_cast
  calc
    _ ≤ c * (9 * logb 2 k.factorial) := by simpa only [mul_assoc] using G
    _ = 9 * (c * logb 2 k.factorial) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num)

end CLRS.Linear.Lower
