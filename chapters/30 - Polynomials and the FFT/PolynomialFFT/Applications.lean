import PolynomialFFT.DFT
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace CLRS.PolynomialFFT

section Semiring
variable {R : Type} [CommSemiring R] {m n : ℕ}

def dft2 (w z : R) (a : Fin m → Fin n → R) (k l : ℕ) : R :=
  ∑ i : Fin m, ∑ j : Fin n, a i j * w^(i.val*k) * z^(j.val*l)

theorem axes_rows_first (w z : R) (a : Fin m → Fin n → R) (k l : ℕ) :
    dft z (fun j => dft w (fun i => a i j) k) l = dft2 w z a k l := by
  unfold dft dft2
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem axes_columns_first (w z : R) (a : Fin m → Fin n → R) (k l : ℕ) :
    dft w (fun i => dft z (a i) l) k = dft2 w z a k l := by
  unfold dft dft2
  simp_rw [Finset.sum_mul, mul_right_comm (a _ _)]

theorem axes_commute (w z : R) (a : Fin m → Fin n → R) (k l : ℕ) :
    dft z (fun j => dft w (fun i => a i j) k) l =
      dft w (fun i => dft z (a i) l) k :=
  (axes_rows_first w z a k l).trans (axes_columns_first w z a k l).symm

end Semiring

section Ring
variable {R : Type} [CommRing R]

/-- The three-product identity applies to a high/low split at b or an even/odd split at X. -/
theorem karatsuba (a b c d t : R) :
    (a+b*t)*(c+d*t) = a*c+((a+b)*(c+d)-a*c-b*d)*t+(b*d)*t^2 := by ring

/-- Count recursive calls of the three-product multiplication schedule. -/
def karatsubaLeaves (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k+1 => 3*karatsubaLeaves k

theorem karatsuba_leaves (k : ℕ) : karatsubaLeaves k = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [karatsubaLeaves,ih,pow_succ,Nat.mul_comm]

/-- Zero-based diagonal representation of a Toeplitz matrix. -/
def toeplitz (d : ℤ → R) (i j : ℕ) : R := d ((i : ℤ)-j)

theorem toeplitz_shift (d : ℤ → R) (i j : ℕ) :
    toeplitz d (i+1) (j+1) = toeplitz d i j := by
  unfold toeplitz
  push_cast
  ring_nf

theorem toeplitz_add (a b : ℤ → R) (i j : ℕ) :
    toeplitz (a+b) i j = toeplitz a i j+toeplitz b i j := rfl

/-- The Toeplitz-vector product is a slice of a zero-extended convolution. -/
theorem toeplitz_convolution (d : ℤ → R) (x : Fin n → R) (i : ℕ) :
    ∑ j : Fin n, toeplitz d i j.val * x j =
      ∑ j : Fin n, d (((n+i : ℕ) : ℤ)-j.val-n)*x j := by
  apply Finset.sum_congr rfl
  intro j _
  unfold toeplitz
  push_cast
  ring_nf

/-- Twice the chirp exponent, in integer exponents so no natural subtraction is truncated. -/
theorem chirp_exponent (j k : ℤ) : 2*(j*k) = j^2+k^2-(k-j)^2 := by ring

end Ring

end CLRS.PolynomialFFT
