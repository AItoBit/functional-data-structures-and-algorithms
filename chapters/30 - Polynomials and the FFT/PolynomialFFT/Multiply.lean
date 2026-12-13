import PolynomialFFT.Inverse
import Mathlib.Algebra.Polynomial.Eval.Degree

open Polynomial
namespace CLRS.PolynomialFFT

variable {R : Type} [Field R] {n : ℕ}

theorem dft_coefficients (p : R[X]) (h : p.natDegree < n) (w : R) (k : ℕ) :
    dft w (fun j : Fin n => p.coeff j.val) k = p.eval (w^k) := by
  rw [eval_eq_sum_range' h,dft]
  simp_rw [← pow_mul, Nat.mul_comm k]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * w^(i*k)) n

/-- Evaluation, pointwise multiplication and interpolation on the root grid. -/
def multiplyGrid (w : R) (p q : R[X]) (k : Fin n) : R :=
  inverseDFT w
    (fun j : Fin n => dft w (fun i : Fin n => p.coeff i.val) j.val *
      dft w (fun i : Fin n => q.coeff i.val) j.val) k

theorem multiplyGrid_correct {w : R} (root : RootOfOrder w n) (hn : (n : R) ≠ 0)
    (p q : R[X]) (hp : p.natDegree < n) (hq : q.natDegree < n)
    (hprod : (p*q).natDegree < n) (k : Fin n) :
    multiplyGrid w p q k = (p*q).coeff k.val := by
  unfold multiplyGrid
  have eq (j : Fin n) :
      dft w (fun i : Fin n => p.coeff i.val) j.val *
        dft w (fun i : Fin n => q.coeff i.val) j.val =
      dft w (fun i : Fin n => (p*q).coeff i.val) j.val := by
    rw [dft_coefficients p hp,dft_coefficients q hq,dft_coefficients (p*q) hprod,eval_mul]
  simp_rw [eq]
  exact inverse_dft root hn _ k

theorem padded_product_degree (p q : R[X]) (h : p.natDegree+q.natDegree < n) :
    (p*q).natDegree < n := (natDegree_mul_le.trans_lt h)

end CLRS.PolynomialFFT
