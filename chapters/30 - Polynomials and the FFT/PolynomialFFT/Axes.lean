import PolynomialFFT.DFT
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Function.Basic

open scoped BigOperators
namespace CLRS.PolynomialFFT

variable {I R : Type} [DecidableEq I] [CommSemiring R] {dim : I → ℕ}

abbrev Tensor (dim : I → ℕ) (R : Type) := (∀ i, Fin (dim i)) → R

/-- Apply the one-dimensional transform to each line parallel to axis i. -/
def along (w : I → R) (i : I) (a : Tensor dim R) : Tensor dim R :=
  fun k => ∑ j : Fin (dim i), a (Function.update k i j)*w i^(j.val*(k i).val)

theorem along_commute (w : I → R) (i j : I) (a : Tensor dim R) :
    along w i (along w j a) = along w j (along w i a) := by
  by_cases h : i = j
  · subst j
    rfl
  · funext k
    unfold along
    simp only [Function.update_of_ne h,Function.update_of_ne (Ne.symm h),Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [Function.update_comm h,mul_right_comm]

def transformAxes (w : I → R) (axes : List I) (a : Tensor dim R) : Tensor dim R :=
  axes.foldr (along w) a

theorem transformAxes_perm (w : I → R) (a : Tensor dim R) {l r : List I} (h : l.Perm r) :
    transformAxes w l a = transformAxes w r a := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [transformAxes,List.foldr_cons] at ih ⊢; rw [ih]
  | swap i j rest => exact along_commute w _ _ (transformAxes w rest a)
  | trans _ _ ih ih' => exact ih.trans ih'

end CLRS.PolynomialFFT
