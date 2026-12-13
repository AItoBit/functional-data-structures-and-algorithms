import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CLRS.MatrixOperations.Tridiagonal

variable {K : Type} [Field K]

structure System (K : Type) where
  lower : ℕ → K
  diagonal : ℕ → K
  upper : ℕ → K
  rhs : ℕ → K

/-- Elimination row k+1 uses the previous pivot and transformed right-hand side. -/
def System.sweep (a : System K) : ℕ → K × K
  | 0 => (a.diagonal 0,a.rhs 0)
  | k+1 =>
    let (p,r) := a.sweep k
    let l := a.lower (k+1)/p
    (a.diagonal (k+1)-l*a.upper k,a.rhs (k+1)-l*r)

/-- Back substitution on the first n rows, with xₙ fixed at zero. -/
def System.back (a : System K) : ℕ → ℕ → K
  | 0, _ => 0
  | fuel+1, k =>
    let (p,r) := a.sweep k
    (r-a.upper k*a.back fuel (k+1))/p

def System.solve (a : System K) (n i : ℕ) : K := a.back (n-i) i

theorem upper_correct (a : System K) {n i : ℕ} (hi : i < n)
    (nz : (a.sweep i).1 ≠ 0) :
    (a.sweep i).1*a.solve n i+a.upper i*a.solve n (i+1) = (a.sweep i).2 := by
  have eq : n-i = n-(i+1)+1 := by omega
  unfold System.solve
  rw [eq]
  change (a.sweep i).1 * (((a.sweep i).2-a.upper i*a.back (n-(i+1)) (i+1)) /
      (a.sweep i).1) + a.upper i*a.back (n-(i+1)) (i+1) = _
  field_simp [nz]

theorem solve_first (a : System K) {n : ℕ} (hn : 0 < n) (nz : a.diagonal 0 ≠ 0) :
    a.diagonal 0*a.solve n 0+a.upper 0*a.solve n 1 = a.rhs 0 :=
  upper_correct a hn nz

theorem solve_next (a : System K) {n i : ℕ} (hi : i+1 < n)
    (prev : (a.sweep i).1 ≠ 0) (curr : (a.sweep (i+1)).1 ≠ 0) :
    a.lower (i+1)*a.solve n i + a.diagonal (i+1)*a.solve n (i+1) +
      a.upper (i+1)*a.solve n (i+2) = a.rhs (i+1) := by
  have p := upper_correct a (show i < n by omega) prev
  have c := upper_correct a hi curr
  change (a.diagonal (i+1)-a.lower (i+1)/(a.sweep i).1*a.upper i)*a.solve n (i+1) +
      a.upper (i+1)*a.solve n (i+2) =
      a.rhs (i+1)-a.lower (i+1)/(a.sweep i).1*(a.sweep i).2 at c
  apply mul_left_cancel₀ prev
  field_simp [prev] at c
  linear_combination c + a.lower (i+1) * p

theorem boundary (a : System K) (n : ℕ) : a.solve n n = 0 := by
  simp [System.solve,System.back]

end CLRS.MatrixOperations.Tridiagonal
