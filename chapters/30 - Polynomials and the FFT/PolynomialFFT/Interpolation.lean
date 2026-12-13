import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Reverse

open Polynomial
open scoped BigOperators

namespace CLRS.PolynomialFFT

section Interpolation

variable {F ι : Type*} [Field F] [DecidableEq ι]

/-- With distinct nodes, degree strictly below the number of nodes is exactly
the bound for unique interpolation. This includes the empty data set. -/
theorem interpolation_unique (s : Finset ι) (nodes values : ι → F)
    (h : Set.InjOn nodes s) :
    ∃! p : F[X], p.degree < (s.card : WithBot ℕ) ∧
      ∀ i ∈ s, p.eval (nodes i) = values i := by
  refine ⟨Lagrange.interpolate s nodes values,
      ⟨Lagrange.degree_interpolate_lt _ h, fun i hi => Lagrange.eval_interpolate_at_node _ h hi⟩,
      ?_⟩
  intro p hp
  exact Lagrange.eq_interpolate_of_eval_eq values h hp.1 hp.2

/-- Interpolation that shares the product of the linear factors.
Each numerator is the quotient by its own linear factor. -/
noncomputable def interpolateShared (s : Finset ι) (nodes values : ι → F) : F[X] :=
  let product := Lagrange.nodal s nodes
  ∑ i ∈ s, C (Lagrange.nodalWeight s nodes i) * (product / (X - C (nodes i))) * C (values i)

theorem interpolateShared_correct (s : Finset ι) (nodes values : ι → F) :
    interpolateShared s nodes values = Lagrange.interpolate s nodes values :=
  (Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C values).symm

/-- Fewer points cannot identify a degree-bounded polynomial, since the nonzero
nodal polynomial can be added without changing any of the given values. -/
theorem fewer_points_not_unique (s : Finset ι) (nodes : ι → F) (n : ℕ)
    (short : s.card < n) (p : F[X]) (hp : p.degree < (n : WithBot ℕ)) :
    ∃ q : F[X], q ≠ p ∧ q.degree < (n : WithBot ℕ) ∧
      ∀ i ∈ s, q.eval (nodes i) = p.eval (nodes i) := by
  let z := Lagrange.nodal s nodes
  have hz : z.degree < (n : WithBot ℕ) := by
    rw [Lagrange.degree_nodal]
    exact WithBot.coe_lt_coe.mpr short
  refine ⟨p+z, ?_, (degree_add_le p z).trans_lt (max_lt hp hz), ?_⟩
  · intro eq
    exact (Lagrange.nodal_monic (s := s) (v := nodes)).ne_zero (add_right_eq_self.mp eq)
  · intro i hi
    rw [eval_add, Lagrange.eval_nodal_at_node hi, add_zero]

/-- Reversing the padded coefficients through degree N replaces each nonzero
node by its reciprocal and rescales its value. -/
theorem reflected_point_value (p : F[X]) (N : ℕ) (bound : p.natDegree ≤ N)
    (x : F) (nx : x ≠ 0) :
    (p.reflect N).eval x⁻¹ = p.eval x / x^N := by
  letI := invertibleOfNonzero nx
  have h := eval₂_reflect_mul_pow (RingHom.id F) x N p bound
  rw [invOf_eq_inv] at h
  exact (eq_div_iff (pow_ne_zero N nx)).mpr h

/-- Pointwise division agrees with exact polynomial division only at nodes
where the divisor is nonzero. A remainder contributes a separate term. -/
theorem pointwise_division (p q d r : F[X]) (h : p = q*d+r) (x : F) (dx : d.eval x ≠ 0) :
    p.eval x / d.eval x = q.eval x + r.eval x / d.eval x := by
  rw [h, eval_add, eval_mul, add_div, mul_div_cancel_right₀ _ dx]

theorem exact_pointwise_division (q d : F[X]) (x : F) (dx : d.eval x ≠ 0) :
    (q*d).eval x / d.eval x = q.eval x := by
  rw [eval_mul, mul_div_cancel_right₀ _ dx]

end Interpolation
end CLRS.PolynomialFFT
