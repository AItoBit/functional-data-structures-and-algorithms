import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace CLRS.PolynomialFFT

def dft {R : Type} [CommSemiring R] {n : ℕ} (w : R) (a : Fin n → R) (k : ℕ) : R :=
  ∑ j : Fin n, a j * w^(j.val*k)

end CLRS.PolynomialFFT
