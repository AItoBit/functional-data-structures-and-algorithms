import MatrixOperations.PositiveDefinite
import Mathlib.Logic.Equiv.Fin.Basic

open Matrix
namespace CLRS.MatrixOperations

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq m] [DecidableEq n]

theorem spd_invertible {A : Matrix n n K} (ha : SPD A) : IsUnit A.det := by
  apply (isUnit_iff_isUnit_det A).mp
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  by_contra hn
  have h := ha.2 (x-y) (sub_ne_zero.mpr hn)
  rw [mulVec_sub,he,sub_self,dotProduct_zero] at h
  exact (lt_irrefl _ h)

theorem leading_spd {B : Matrix m m K} {C : Matrix m n K} {D : Matrix n n K}
    (h : SPD (fromBlocks B C Cᵀ D)) : SPD B := by
  let e : m ↪ m ⊕ n := ⟨Sum.inl,Sum.inl_injective⟩
  exact principal_spd e h

theorem schur_spd {B : Matrix m m K} {C : Matrix m n K} {D : Matrix n n K}
    (h : SPD (fromBlocks B C Cᵀ D)) : SPD (D-Cᵀ*B⁻¹*C) := by
  have hb := leading_spd h
  have inv := spd_invertible hb
  have hd : Dᵀ = D := congrArg toBlocks₂₂ h.1
  refine ⟨by rw [transpose_sub,transpose_mul,transpose_mul,transpose_nonsing_inv,
    hb.1,hd,transpose_transpose,Matrix.mul_assoc],?_⟩
  intro x hx
  let u := -(B⁻¹ *ᵥ (C *ᵥ x))
  let v : m ⊕ n → K := Sum.elim u x
  have nz : v ≠ 0 := by
    intro eq
    apply hx
    funext j
    exact congrFun eq (Sum.inr j)
  have bu : B *ᵥ u = -(C *ᵥ x) := by
    rw [show u = -(B⁻¹ *ᵥ (C *ᵥ x)) from rfl,mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ inv,one_mulVec]
  have hu : Cᵀ *ᵥ u + D *ᵥ x = (D-Cᵀ*B⁻¹*C) *ᵥ x := by
    rw [show u = -(B⁻¹ *ᵥ (C *ᵥ x)) from rfl,mulVec_neg,
      mulVec_mulVec,mulVec_mulVec,sub_mulVec,sub_eq_neg_add]
  have applied : fromBlocks B C Cᵀ D *ᵥ v =
      Sum.elim (0 : m → K) ((D-Cᵀ*B⁻¹*C) *ᵥ x) := by
    rw [fromBlocks_mulVec]
    change Sum.elim (B *ᵥ u + C *ᵥ x) (Cᵀ *ᵥ u + D *ᵥ x) = _
    rw [hu,bu,neg_add_cancel]
  have pos := h.2 v nz
  rw [applied] at pos
  change 0 < Sum.elim u x ⬝ᵥ Sum.elim (0 : m → K) ((D-Cᵀ*B⁻¹*C) *ᵥ x) at pos
  simpa [sumElim_dotProduct_sumElim] using pos

theorem determinant_positive : ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) K),
    SPD A → 0 < A.det := by
  intro k
  induction k with
  | zero =>
    intro A _
    simp [det_isEmpty]
  | succ k ih =>
    intro A ha
    let e : Fin 1 ⊕ Fin k ≃ Fin (k+1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
    let M := A.submatrix e e
    have hm : SPD M := principal_spd e.toEmbedding ha
    let B := M.toBlocks₁₁
    let C := M.toBlocks₁₂
    let D := M.toBlocks₂₂
    have block : fromBlocks B C Cᵀ D = M := by
      have symm : M.toBlocks₂₁ = Cᵀ := by
        ext i j
        exact (congrFun (congrFun hm.1 (Sum.inl j)) (Sum.inr i))
      rw [← symm]
      exact fromBlocks_toBlocks M
    have hp : SPD (fromBlocks B C Cᵀ D) := block.symm ▸ hm
    have hb := leading_spd hp
    have posB : 0 < B.det := by
      rw [det_unique]
      exact positive_diagonal hb _
    have posS := ih _ (schur_spd hp)
    rw [← det_submatrix_equiv_self e A]
    change 0 < M.det
    rw [← block,schur_determinant _ _ _ _ (spd_invertible hb)]
    exact mul_pos posB posS

theorem leading_determinant_positive {k n : ℕ} (h : k ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (ha : SPD A) :
    0 < (A.submatrix (Fin.castLE h) (Fin.castLE h)).det :=
  determinant_positive _ _ (principal_spd ⟨Fin.castLE h,Fin.castLE_injective h⟩ ha)

end CLRS.MatrixOperations
