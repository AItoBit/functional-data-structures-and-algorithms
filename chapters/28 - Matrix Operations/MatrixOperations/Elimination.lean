import MatrixOperations.Blocks
import Multithreaded.MatrixElimination

open Matrix
namespace CLRS.MatrixOperations

namespace Elimination

export CLRS.Multithreaded.MatrixElimination (lu lup lupSolve solveLower solveUpper lower upper
  eliminate_row eliminate_trailing solveLower_step solveUpper_step substitution_work)

variable {n K : Type} [Fintype n] [DecidableEq n] [Field K]

/-- A factorization certificate gives a solution of the original system, via
the two triangular systems. The permutation is applied to the rows of A and b. -/
theorem solve_lup (A L U : Matrix n n K) (p : n ≃ n) (b x y : n → K)
    (fact : A.submatrix p id = L*U) (first : L *ᵥ y = b ∘ p)
    (second : U *ᵥ x = y) : A *ᵥ x = b := by
  funext i
  obtain ⟨j,rfl⟩ := p.surjective i
  have eq : (A.submatrix p id *ᵥ x) j = (L *ᵥ (U *ᵥ x)) j := by
    rw [fact,mulVec_mulVec]
  rw [second,first] at eq
  exact eq

theorem solution_unique (A : Matrix n n K) (b x y : n → K)
    (ha : IsUnit A.det) (hx : A *ᵥ x = b) (hy : A *ᵥ y = b) : x = y := by
  have h (z : n → K) : A⁻¹ *ᵥ (A *ᵥ z) = z := by
    rw [mulVec_mulVec,nonsing_inv_mul _ ha,one_mulVec]
  rw [← h x,← h y,hx,hy]

theorem determinant_lup (A L U : Matrix n n K) (p : n ≃ n)
    (fact : A.submatrix p id = L*U) :
    (A.submatrix p id).det = L.det*U.det := by rw [fact,det_mul]

end Elimination
end CLRS.MatrixOperations
