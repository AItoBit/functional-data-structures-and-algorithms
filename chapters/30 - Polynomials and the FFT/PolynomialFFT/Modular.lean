import PolynomialFFT.Inverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace CLRS.PolynomialFFT

theorem root_of_orderOf {R : Type} [Monoid R] {w : R} {n : ℕ}
    (h : orderOf w = n) : RootOfOrder w n := by
  refine ⟨h ▸ pow_orderOf_eq_one w,fun i hi hn eq => ?_⟩
  have dvd := orderOf_dvd_of_pow_eq_one eq
  rw [h] at dvd
  exact (not_le_of_gt hn) (Nat.le_of_dvd hi dvd)

theorem prime_grid {p n k : ℕ} [Fact p.Prime] (hn : 0 < n) (hk : k ≠ 0)
    (size : p - 1 = k*n) (g : ZMod p) (hg : orderOf g = p-1) :
    RootOfOrder (g^k) n := by
  apply root_of_orderOf
  rw [orderOf_pow_of_dvd hk (by rw [hg,size]; exact dvd_mul_right k n),hg,size]
  exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)

theorem prime_grid_inverse {p n k : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hk : k ≠ 0)
    (size : p - 1 = k*n) (g : ZMod p) (hg : orderOf g = p-1)
    (a : Fin n → ZMod p) (i : Fin n) :
    inverseDFT (g^k) (fun j => dft (g^k) a j.val) i = a i := by
  apply inverse_dft (prime_grid hn hk size g hg)
  intro z
  have dle : n ≤ k*n := by
    simpa using Nat.mul_le_mul_right n (Nat.pos_of_ne_zero hk)
  have pl : n < p := by have := hp.out.two_le; omega
  have dvd := (ZMod.natCast_zmod_eq_zero_iff_dvd n p).mp z
  exact (not_le_of_gt pl) (Nat.le_of_dvd hn dvd)

def modularFixture : Fin 8 → ZMod 17 :=
  fun i => ([0,5,3,7,7,2,1,6] : List (ZMod 17))[i.val]'(by simpa using i.isLt)

/-- An even length need not be invertible in the composite-modulus construction.
At n=6 and t=1 the modulus is 9. -/
theorem even_modulus_counterexample : ¬ IsUnit (6 : ZMod 9) := by
  intro h
  obtain ⟨u,hu⟩ := h
  have eq : (6 : ZMod 9) * (↑u⁻¹ : ZMod 9) = 1 := by rw [← hu]; exact u.mul_inv
  have three : (3 : ZMod 9) * 6 = 0 := by decide
  have impossible : (3 : ZMod 9) = 0 := calc
    _ = 3 * ((6 : ZMod 9) * ↑u⁻¹) := by rw [eq,mul_one]
    _ = 0 := by rw [← mul_assoc,three,zero_mul]
  exact (by decide : (3 : ZMod 9) ≠ 0) impossible

end CLRS.PolynomialFFT
