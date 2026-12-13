import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace CLRS.PolynomialFFT

section Coefficients

variable {R : Type*} [CommSemiring R]

/-- Coefficients in ascending order, with implicit zero padding. -/
noncomputable def ofCoeffs : List R → R[X]
  | [] => 0
  | a :: as => C a + X * ofCoeffs as

@[simp] theorem coeff_ofCoeffs (as : List R) (i : ℕ) :
    (ofCoeffs as).coeff i = as.getD i 0 := by
  induction as generalizing i with
  | nil => simp [ofCoeffs, List.getD]
  | cons a as ih =>
    cases i with
    | zero => simp [ofCoeffs, List.getD]
    | succ i => simp [ofCoeffs, List.getD, ih i]

theorem degree_ofCoeffs_lt (as : List R) : (ofCoeffs as).degree < (as.length : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_ofCoeffs]
  have h : ¬ i < as.length := by simpa using hi
  simp [List.getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)]

/-- Horner evaluation for an ascending coefficient list. -/
def horner (x : R) : List R → R
  | [] => 0
  | a :: as => a + x * horner x as

@[simp] theorem horner_correct (x : R) (as : List R) :
    horner x as = (ofCoeffs as).eval x := by
  induction as with
  | nil => simp [horner,ofCoeffs]
  | cons a as ih => simp [horner,ofCoeffs,ih]

def coefficientAdd (as bs : List R) : List R :=
  (List.range (max as.length bs.length)).map (fun i => as.getD i 0 + bs.getD i 0)

theorem coefficientAdd_correct (as bs : List R) :
    ofCoeffs (coefficientAdd as bs) = ofCoeffs as + ofCoeffs bs := by
  ext i
  simp only [coeff_add,coeff_ofCoeffs,coefficientAdd,List.getD,List.getElem?_map]
  by_cases h : i < max as.length bs.length
  · simp [List.getElem?_range h]
  · have ha : as.length ≤ i := (le_max_left _ _).trans (Nat.le_of_not_gt h)
    have hb : bs.length ≤ i := (le_max_right _ _).trans (Nat.le_of_not_gt h)
    have hl : (List.range (max as.length bs.length)).length ≤ i := by
      simpa using Nat.le_of_not_gt h
    simp [List.getElem?_eq_none_iff.mpr ha,List.getElem?_eq_none_iff.mpr hb,
      List.getElem?_eq_none_iff.mpr hl]

def convolution (as bs : List R) (k : ℕ) : R :=
  ((List.range (k+1)).map fun i => as.getD i 0 * bs.getD (k-i) 0).sum

theorem convolution_correct (as bs : List R) (k : ℕ) :
    convolution as bs k = (ofCoeffs as * ofCoeffs bs).coeff k := by
  have listSum (f : ℕ → R) (n : ℕ) :
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_ofCoeffs, convolution, listSum, Nat.succ_eq_add_one]

/-- Point-value arithmetic commutes with polynomial arithmetic at every node. -/
def pointValues {ι : Type*} (p : R[X]) (nodes : ι → R) : ι → R := fun i => p.eval (nodes i)

theorem pointValues_add_mul {ι : Type*} (nodes : ι → R) (p q : R[X]) :
    pointValues (p+q) nodes = pointValues p nodes + pointValues q nodes ∧
    pointValues (p*q) nodes = pointValues p nodes * pointValues q nodes := by
  constructor <;> funext i <;> simp [pointValues]

end Coefficients

section SyntheticDivision

variable {R : Type*} [CommRing R]

/-- Synthetic division by X − x visits the input coefficients from high to low.
The first component stores the quotient in ascending order. -/
def synthetic (x : R) : List R → List R × R
  | [] => ([],0)
  | [a] => ([],a)
  | a :: b :: bs =>
    let (q,r) := synthetic x (b :: bs)
    (r :: q,a + x*r)

private theorem twoCoeffsInduction {α : Type*} {P : List α → Prop}
    (empty : P []) (single : ∀ a, P [a])
    (step : ∀ a b bs, P (b :: bs) → P (a :: b :: bs)) : ∀ as, P as
  | [] => empty
  | [a] => single a
  | a :: b :: bs => step a b bs (twoCoeffsInduction empty single step (b :: bs))

theorem synthetic_remainder (x : R) (as : List R) : (synthetic x as).2 = horner x as := by
  induction as using twoCoeffsInduction with
  | empty => rfl
  | single a => simp [synthetic,horner]
  | step a b bs ih =>
    simp only [synthetic,horner,Prod.snd] at ih ⊢
    rw [ih]

theorem synthetic_quotient_length (x : R) (as : List R) :
    (synthetic x as).1.length = as.length - 1 := by
  induction as using twoCoeffsInduction with
  | empty => rfl
  | single a => rfl
  | step a b bs ih =>
    simp only [synthetic,Prod.fst,List.length_cons]
    rw [ih]
    simp

theorem synthetic_correct (x : R) (as : List R) :
    ofCoeffs as = (X-C x) * ofCoeffs (synthetic x as).1 + C (synthetic x as).2 := by
  induction as using twoCoeffsInduction with
  | empty => simp [ofCoeffs,synthetic]
  | single a => simp [ofCoeffs,synthetic]
  | step a b bs ih =>
    rw [ofCoeffs, ih]
    simp only [synthetic,ofCoeffs,Prod.fst,Prod.snd,C_add,C_mul]
    ring

theorem synthetic_div_mod [Nontrivial R] (x : R) (as : List R) :
    ofCoeffs as /ₘ (X-C x) = ofCoeffs (synthetic x as).1 ∧
    ofCoeffs as %ₘ (X-C x) = C (synthetic x as).2 := by
  refine div_modByMonic_unique _ _ (monic_X_sub_C x) ⟨?_,?_⟩
  · rw [add_comm]
    exact (synthetic_correct x as).symm
  · rw [degree_X_sub_C]
    exact degree_C_le.trans_lt (by decide)

theorem linear_remainder (x : R) (p : R[X]) :
    p %ₘ (X-C x) = C (p.eval x) :=
  modByMonic_X_sub_C_eq_C_eval p x

end SyntheticDivision

noncomputable def indicatorPolynomial (s : Finset ℕ) : ℕ[X] :=
  ∑ j ∈ s, monomial j 1

@[simp] theorem indicatorPolynomial_coeff (s : Finset ℕ) (j : ℕ) :
    (indicatorPolynomial s).coeff j = if j ∈ s then 1 else 0 := by
  simp [indicatorPolynomial,finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq']

/-- The coefficient of X^k counts ordered realizations of k as a Cartesian sum. -/
theorem cartesian_sum_count (s t : Finset ℕ) (k : ℕ) :
    (indicatorPolynomial s * indicatorPolynomial t).coeff k =
      ((Finset.antidiagonal k).filter fun ij => ij.1 ∈ s ∧ ij.2 ∈ t).card := by
  rw [coeff_mul,Finset.card_filter]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases a : ij.1 ∈ s <;> by_cases b : ij.2 ∈ t <;> simp [a,b]

end CLRS.PolynomialFFT
