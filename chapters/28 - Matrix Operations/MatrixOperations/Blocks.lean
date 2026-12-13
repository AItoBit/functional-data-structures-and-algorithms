import MatrixOperations.LeastSquares
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix
namespace CLRS.MatrixOperations

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]

theorem square_encodes_product (A : Matrix m n K) (B : Matrix n m K) :
    toBlocks₁₁ ((fromBlocks 0 A B 0) * (fromBlocks 0 A B 0)) = A*B := by
  rw [fromBlocks_multiply]
  simp

variable [DecidableEq m] [DecidableEq n]

theorem inverse_encodes_product (A B : Matrix n n K) :
    let T := fromBlocks (1 : Matrix n n K) A 0 1
    let B₀ := fromBlocks (0 : Matrix n n K) 0 0 B
    toBlocks₁₂ (toBlocks₁₂ ((fromBlocks T B₀ 0
      (1 : Matrix (n ⊕ n) (n ⊕ n) K))⁻¹)) = A*B := by
  let T := fromBlocks (1 : Matrix n n K) A (0 : Matrix n n K) 1
  let B₀ := fromBlocks (0 : Matrix n n K) 0 0 B
  let Tinv : Matrix (n ⊕ n) (n ⊕ n) K := fromBlocks (1 : Matrix n n K) (-A) 0 1
  have t : T * Tinv = 1 := by
    simp [T,Tinv,fromBlocks_multiply,fromBlocks_one]
  let W := fromBlocks T B₀ 0 (1 : Matrix (n ⊕ n) (n ⊕ n) K)
  let V := fromBlocks Tinv (-(Tinv*B₀)) 0 (1 : Matrix (n ⊕ n) (n ⊕ n) K)
  have w : W * V = 1 := by
    dsimp [W,V]
    rw [fromBlocks_multiply]
    simp [← Matrix.mul_assoc,t,fromBlocks_one]
  have hi : W⁻¹ = V := by
    have unit : IsUnit W.det := by
      have eq := congrArg Matrix.det w
      rw [det_mul,det_one] at eq
      exact isUnit_iff_ne_zero.mpr (fun z => by simp [z] at eq)
    calc
      W⁻¹ = W⁻¹ * (W*V) := by rw [w,Matrix.mul_one]
      _ = V := nonsing_inv_mul_cancel_left _ _ unit
  change toBlocks₁₂ (toBlocks₁₂ W⁻¹) = A*B
  rw [hi]
  simp [V,Tinv,B₀,fromBlocks_multiply,fromBlocks_neg]

theorem schur_factorization (B : Matrix m m K) (C : Matrix m n K)
    (E : Matrix n m K) (D : Matrix n n K) (h : IsUnit B.det) :
    fromBlocks B C E D =
      fromBlocks 1 0 (E*B⁻¹) 1 * fromBlocks B C 0 (D-E*B⁻¹*C) := by
  rw [fromBlocks_multiply]
  simp [nonsing_inv_mul_cancel_right _ _ h]

theorem schur_determinant (B : Matrix m m K) (C : Matrix m n K)
    (E : Matrix n m K) (D : Matrix n n K) (h : IsUnit B.det) :
    (fromBlocks B C E D).det = B.det * (D-E*B⁻¹*C).det := by
  rw [schur_factorization B C E D h, det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁]
  simp

theorem inverse_via_adjoint (A : Matrix n n K) [StarRing K] (h : IsUnit A.det) :
    (Aᴴ*A)⁻¹*Aᴴ = A⁻¹ := by
  have unit : IsUnit (Aᴴ*A).det := by
    rw [det_mul,det_conjTranspose]
    exact (h.map (starRingEnd K)).mul h
  calc
    (Aᴴ*A)⁻¹*Aᴴ = ((Aᴴ*A)⁻¹*Aᴴ)*(A*A⁻¹) := by rw [mul_nonsing_inv _ h,Matrix.mul_one]
    _ = A⁻¹ := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc ((Aᴴ*A)⁻¹),nonsing_inv_mul _ unit,Matrix.one_mul]

end CLRS.MatrixOperations
