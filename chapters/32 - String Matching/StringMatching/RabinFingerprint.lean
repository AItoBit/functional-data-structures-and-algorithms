import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

namespace CLRS.StringMatching.RabinKarp
open Polynomial

def bitValue (R : Type) [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- Least significant bit first, as in the coefficient indexing in Exercise 32.2-4. -/
noncomputable def bitPolynomial (R : Type) [CommRing R] : List Bool → R[X]
  | [] => 0
  | b::bs => C (bitValue R b) + X * bitPolynomial R bs

theorem bitPolynomial_coeff {R : Type} [CommRing R] (bs : List Bool) (i : ℕ) :
    (bitPolynomial R bs).coeff i = bitValue R (bs[i]?.getD false) := by
  induction bs generalizing i with
  | nil => simp [bitPolynomial,bitValue]
  | cons b bs ih =>
    cases i with
    | zero => simp [bitPolynomial]
    | succ i => simp [bitPolynomial,coeff_X_mul,ih]

theorem bitPolynomial_eq_of_same_length {R : Type} [CommRing R] [Nontrivial R]
    (a b : List Bool) (len : a.length = b.length)
    (eq : bitPolynomial R a = bitPolynomial R b) : a = b := by
  apply List.ext_getElem len
  intro i ha hb
  have coeff := congrArg (fun p : R[X] => p.coeff i) eq
  have val (x y : Bool) (h : bitValue R x = bitValue R y) : x = y := by
    cases x <;> cases y <;> simp_all [bitValue,one_ne_zero,zero_ne_one]
  apply val
  simpa only [bitPolynomial_coeff,List.getElem?_eq_getElem,ha,hb,Option.getD_some] using coeff

noncomputable def agreeingPoints (q : ℕ) [Fact q.Prime] (a b : List Bool) : Finset (ZMod q) :=
  Finset.univ.filter fun x => (bitPolynomial (ZMod q) a).eval x = (bitPolynomial (ZMod q) b).eval x

/-- At most n-1 residues agree when the length-n bit strings differ. -/
theorem fingerprint_collision_count {q : ℕ} [Fact q.Prime] {a b : List Bool}
    (len : a.length = b.length) (different : a ≠ b) :
    (agreeingPoints q a b).card < a.length := by
  let D := bitPolynomial (ZMod q) a - bitPolynomial (ZMod q) b
  have nz : D ≠ 0 := fun h =>
    different (bitPolynomial_eq_of_same_length a b len (sub_eq_zero.mp h))
  have small : D.degree < a.length := by
    apply (degree_lt_iff_coeff_zero D a.length).mpr
    intro i hi
    have h : b.length ≤ i := len ▸ hi
    simp [D,bitPolynomial_coeff,List.getElem?_eq_none_iff.mpr hi,
      List.getElem?_eq_none_iff.mpr h,bitValue]
  have sub : (agreeingPoints q a b).val ⊆ D.roots := by
    intro x h
    have hm : x ∈ agreeingPoints q a b := by simpa using h
    have e := (Finset.mem_filter.mp hm).2
    exact (mem_roots nz).mpr (by simp [IsRoot,D,e])
  have bound := card_le_degree_of_subset_roots sub
  rw [degree_eq_natDegree nz] at small
  exact bound.trans_lt (WithBot.coe_lt_coe.mp small)

/-- Relative to uniform sampling in Z/qZ, this integer count is the
strict 1/1000 collision bound in the exercise. -/
theorem fingerprint_thousand {q : ℕ} [Fact q.Prime] {a b : List Bool}
    (len : a.length = b.length) (different : a ≠ b) (large : 1000*a.length < q) :
    1000*(agreeingPoints q a b).card < Fintype.card (ZMod q) := by
  rw [ZMod.card]
  have e := fingerprint_collision_count (q:=q) len different
  omega

theorem fingerprint_identical (q : ℕ) [Fact q.Prime] (a : List Bool) :
    agreeingPoints q a a = Finset.univ := by simp [agreeingPoints]

end CLRS.StringMatching.RabinKarp
