import MatrixOperations.Blocks
import Mathlib.Tactic.Linarith

open Matrix
namespace CLRS.MatrixOperations

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

def SPD (A : Matrix n n K) : Prop :=
  Aᵀ = A ∧ ∀ x : n → K, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

theorem gram_spd (A : Matrix m n K) (inj : Function.Injective A.mulVec) : SPD (Aᵀ*A) := by
  refine ⟨by simp,fun x nz => ?_⟩
  rw [gram_quadratic]
  refine lt_of_le_of_ne (energy_nonneg _) (fun eq => nz (inj ?_))
  rw [mulVec_zero]
  exact energy_eq_zero eq.symm

theorem positive_diagonal [DecidableEq n] {A : Matrix n n K} (ha : SPD A) (i : n) :
    0 < A i i := by
  let e : n → K := Pi.single i 1
  have nz : e ≠ 0 := by
    intro eq
    have q := congrFun eq i
    simpa [e] using q
  simpa [e,single_dotProduct,mulVec_single_one] using ha.2 e nz

theorem principal_spd [DecidableEq n] [DecidableEq m] (f : m ↪ n) {A : Matrix n n K}
    (ha : SPD A) : SPD (A.submatrix f f) := by
  classical
  refine ⟨by rw [transpose_submatrix,ha.1],fun x nx => ?_⟩
  let y (i : n) : K := if h : ∃ j, f j = i then x (Classical.choose h) else 0
  have same (j : m) : y (f j) = x j := by
    have h : ∃ k, f k = f j := ⟨j,rfl⟩
    change (if h : ∃ k, f k = f j then x (Classical.choose h) else 0) = x j
    rw [dif_pos h,f.injective (Classical.choose_spec h)]
  have sum (g : n → K) : ∑ i, y i * g i = ∑ j, x j * g (f j) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun i => ∃ j, f j = i) (f := fun i => y i*g i)]
    have zeros : ∑ i ∈ Finset.univ.filter (fun i => ¬ ∃ j, f j = i), y i*g i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [y,(Finset.mem_filter.mp hi).2]
    rw [zeros,add_zero]
    symm
    apply Finset.sum_bij (fun j _ => f j)
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩
    · exact fun _ _ _ _ eq => f.injective eq
    · intro i hi
      obtain ⟨j,rfl⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨j,Finset.mem_univ _,rfl⟩
    · intro j _
      rw [same]
  have ny : y ≠ 0 := by
    intro e
    apply nx
    funext j
    rw [← same,e]
    rfl
  have eq : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A.submatrix f f *ᵥ x) := by
    unfold dotProduct
    rw [sum]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold mulVec dotProduct
    simp_rw [mul_comm (A (f j) _)]
    rw [sum]
    simp [submatrix,mul_comm]
  rw [← eq]
  exact ha.2 y ny

end CLRS.MatrixOperations
