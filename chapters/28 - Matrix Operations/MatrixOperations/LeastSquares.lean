import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Matrix
namespace CLRS.MatrixOperations

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

def residual (A : Matrix m n K) (b : m → K) (x : n → K) := b - A *ᵥ x

def energy (u : m → K) : K := u ⬝ᵥ u

theorem energy_nonneg (u : m → K) : 0 ≤ energy u := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem energy_eq_zero {u : m → K} (h : energy u = 0) : u = 0 := by
  funext i
  have b := Finset.single_le_sum (f := fun j => u j * u j)
    (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  change u i * u i ≤ energy u at b
  rw [h] at b
  exact mul_self_eq_zero.mp (le_antisymm b (mul_self_nonneg _))

theorem gram_quadratic (A : Matrix m n K) (v : n → K) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = energy (A *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem residual_orthogonal {A : Matrix m n K} {b : m → K} {x : n → K}
    (h : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) (v : n → K) :
    (A *ᵥ v) ⬝ᵥ residual A b x = 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, residual, mulVec_sub,
    mulVec_mulVec, h, sub_self, dotProduct_zero]

theorem least_squares_identity {A : Matrix m n K} {b : m → K} {x : n → K}
    (h : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) (y : n → K) :
    energy (residual A b y) =
      energy (residual A b x) + energy (A *ᵥ (y-x)) := by
  have eq : residual A b y = residual A b x - A *ᵥ (y-x) := by
    rw [residual,residual,mulVec_sub]
    abel
  rw [eq,energy,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    residual_orthogonal h, dotProduct_comm (residual A b x) (A *ᵥ (y-x)), residual_orthogonal h]
  change energy (residual A b x) - 0 - (0 - energy (A *ᵥ (y-x))) = _
  ring

theorem least_squares_minimizes {A : Matrix m n K} {b : m → K} {x : n → K}
    (h : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) (y : n → K) :
    energy (residual A b x) ≤ energy (residual A b y) := by
  rw [least_squares_identity h y]
  exact le_add_of_nonneg_right (energy_nonneg (A *ᵥ (y-x)))

variable [DecidableEq n]

noncomputable def pseudoInverse (A : Matrix m n K) : Matrix n m K := (Aᵀ*A)⁻¹ * Aᵀ

theorem normal_solution (A : Matrix m n K) (b : m → K) (h : IsUnit (Aᵀ*A).det) :
    (Aᵀ*A) *ᵥ (pseudoInverse A *ᵥ b) = Aᵀ *ᵥ b := by
  rw [pseudoInverse,mulVec_mulVec,← Matrix.mul_assoc,mul_nonsing_inv _ h,Matrix.one_mul]

theorem penrose [DecidableEq m] (A : Matrix m n K) (h : IsUnit (Aᵀ*A).det) :
    A*pseudoInverse A*A = A ∧ pseudoInverse A*A*pseudoInverse A = pseudoInverse A ∧
    (A*pseudoInverse A)ᵀ = A*pseudoInverse A ∧ (pseudoInverse A*A)ᵀ = pseudoInverse A*A := by
  have pa : pseudoInverse A*A = 1 := by
    rw [pseudoInverse,Matrix.mul_assoc,nonsing_inv_mul _ h]
  have g : (Aᵀ*A)ᵀ = Aᵀ*A := by simp
  refine ⟨by rw [Matrix.mul_assoc,pa,Matrix.mul_one],by rw [pa,Matrix.one_mul],?_,by rw [pa,transpose_one]⟩
  rw [pseudoInverse,transpose_mul,transpose_mul,transpose_transpose,transpose_nonsing_inv,g]
  exact Matrix.mul_assoc _ _ _

end CLRS.MatrixOperations

open Matrix
namespace CLRS.MatrixOperations

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

theorem least_squares_unique {A : Matrix m n K} {b : m → K} {x y : n → K}
    (h : (Aᵀ*A) *ᵥ x = Aᵀ *ᵥ b) (inj : Function.Injective A.mulVec)
    (hy : energy (residual A b y) ≤ energy (residual A b x)) : y = x := by
  rw [least_squares_identity h y] at hy
  have e : energy (A *ᵥ (y-x)) = 0 :=
    le_antisymm (nonpos_of_add_le_right hy) (energy_nonneg _)
  have z : A *ᵥ (y-x) = A *ᵥ 0 := by
    rw [mulVec_zero]
    exact energy_eq_zero e
  exact sub_eq_zero.mp (inj z)

end CLRS.MatrixOperations
