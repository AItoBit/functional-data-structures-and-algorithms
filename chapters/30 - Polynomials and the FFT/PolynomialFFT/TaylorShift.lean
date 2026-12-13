import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace CLRS.PolynomialFFT

section TaylorShift

variable {F : Type*} [Field F]

/-- Every derivative at x is its Taylor coefficient multiplied by the
corresponding factorial. This statement remains valid in positive characteristic. -/
theorem derivative_from_taylor (p : F[X]) (x : F) (r : ℕ) :
    (derivative^[r] p).eval x = (Nat.factorial r : F) * (taylor x p).coeff r := by
  rw [taylor_coeff, ← nsmul_eq_mul]
  have h := congrFun (factorial_smul_hasseDeriv (R := F) (k := r)) p
  rw [← h]
  simp [LinearMap.smul_apply,eval_smul]

theorem evaluate_taylor (p : F[X]) (x z : F) :
    (taylor x p).eval z = p.eval (x+z) := by
  simp [taylor_eval,add_comm]

variable [CharZero F]

/-- The diagonal of the convolution with the reversed exponential coefficients
gives the shifted coefficients, after division by the output factorial. -/
def scaledShiftCoefficient (p : F[X]) (x : F) (bound r : ℕ) : F :=
  ∑ j ∈ Finset.range bound,
    (p.coeff (j+r) * (Nat.factorial (j+r) : F)) * (x^j / (Nat.factorial j : F))

private theorem choose_cast_mul_factorials (j r : ℕ) :
    (((j+r).choose r : ℕ) : F) * (Nat.factorial j : F) * (Nat.factorial r : F) =
      (Nat.factorial (j+r) : F) := by
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j r

theorem scaledShift_correct (p : F[X]) (x : F) (bound r : ℕ)
    (degreeBound : p.natDegree < bound) :
    (taylor x p).coeff r = scaledShiftCoefficient p x bound r / (Nat.factorial r : F) := by
  have hd : (hasseDeriv r p).natDegree < bound := by
    refine lt_of_le_of_lt ?_ degreeBound
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (hj.trans_le (Nat.le_add_right _ _)),
      mul_zero]
  rw [taylor_coeff, eval_eq_sum_range' hd, scaledShiftCoefficient, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hasseDeriv_coeff]
  have jn : (Nat.factorial j : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have rn : (Nat.factorial r : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [← choose_cast_mul_factorials (F := F) j r]
  field_simp [jn,rn]
  <;> ring

theorem derivative_as_scaledShift (p : F[X]) (x : F) (bound r : ℕ)
    (degreeBound : p.natDegree < bound) :
    (derivative^[r] p).eval x = scaledShiftCoefficient p x bound r := by
  rw [derivative_from_taylor, scaledShift_correct _ _ _ _ degreeBound, mul_div_cancel₀]
  exact_mod_cast Nat.factorial_ne_zero r

/-- Truncation of an indexed coefficient sequence as a polynomial. -/
noncomputable def coefficientPolynomial (n : ℕ) (a : ℕ → F) : F[X] :=
  ∑ j ∈ Finset.range n, monomial j (a j)

@[simp] theorem coefficientPolynomial_coeff (n : ℕ) (a : ℕ → F) (i : ℕ) :
    (coefficientPolynomial n a).coeff i = if i < n then a i else 0 := by
  simp [coefficientPolynomial,finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq']

/-- Factorially weighted polynomial used for all derivative orders at once. -/
noncomputable def factorialPolynomial (p : F[X]) (N : ℕ) : F[X] :=
  coefficientPolynomial (N+1) (fun j => p.coeff j * (Nat.factorial j : F))

/-- The factor containing the reversed coefficients of the exponential series. -/
noncomputable def reversedExponential (x : F) (N : ℕ) : F[X] :=
  coefficientPolynomial (N+1) (fun j => x^(N-j) / (Nat.factorial (N-j) : F))

theorem all_derivatives_via_product (p : F[X]) (x : F) (N : ℕ) (degreeBound : p.natDegree ≤ N)
    (r : ℕ) :
    (derivative^[r] p).eval x =
      (factorialPolynomial p N * reversedExponential x N).coeff (N+r) := by
  rw [derivative_as_scaledShift p x (N+1) r (by omega),mul_comm,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f (j : ℕ) := (reversedExponential x N).coeff j * (factorialPolynomial p N).coeff (N+r-j)
  change scaledShiftCoefficient p x (N+1) r = ∑ j ∈ Finset.range (N+r+1), f j
  have sub : Finset.range (N+1) ⊆ Finset.range (N+r+1) := by
    intro j h
    simp only [Finset.mem_range] at h ⊢
    omega
  rw [← Finset.sum_subset sub (fun j _ hj => by
    have h : ¬ j < N+1 := by simpa using hj
    simp [f,reversedExponential,h])]
  rw [← Finset.sum_range_reflect f (N+1)]
  unfold scaledShiftCoefficient
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j < N+1 := Finset.mem_range.mp hj
  have hn : N+1-1-j < N+1 := by omega
  have hi : N+r-(N+1-1-j) = j+r := by omega
  have hj' : N-(N+1-1-j) = j := by omega
  simp only [f,reversedExponential,factorialPolynomial,coefficientPolynomial_coeff,hi,hj',
    if_pos hn]
  split_ifs with hb
  · exact mul_comm _ _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+r)]
    simp

end TaylorShift
end CLRS.PolynomialFFT
