import PolynomialFFT.ToeplitzFFT
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace CLRS.PolynomialFFT

namespace Chirp

def triangle (j : ℤ) := j*(j-1)/2

private theorem triangle_twice (j : ℤ) : 2*triangle j = j*(j-1) := by
  have div : 2 ∣ j*(j-1) := by
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · have eq : j = 2*(j/2) := by omega
      refine ⟨(j/2)*(j-1),?_⟩
      linear_combination eq*(j-1)
    · have eq : j-1 = 2*(j/2) := by omega
      refine ⟨j*(j/2),?_⟩
      linear_combination eq*j
  unfold triangle
  rw [mul_comm,Int.ediv_mul_cancel div]

theorem triangle_identity (j k : ℤ) :
    triangle k + triangle (j+1) - triangle (k-j) = j*k := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_sub,mul_add,triangle_twice,triangle_twice,triangle_twice]
  ring

variable {F : Type} [Field F] {n : ℕ}

private theorem zero_transform (a : Fin n → F) (i : Fin n) :
    dft 0 a i.val =
      if i.val = 0 then ∑ j : Fin n, a j else a ⟨0,by have := i.isLt; omega⟩ := by
  unfold dft
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hn : 0 < n := by have := i.isLt; omega
    let j0 : Fin n := ⟨0,hn⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro j _ hj
      have jnz : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      rw [zero_pow (mul_ne_zero jnz h),mul_zero]
    · simp

/-- Chirp via a single Toeplitz convolution. Integer triangular exponents avoid
selecting a square root of the user-supplied evaluation ratio. -/
def fft [DecidableEq F] (d : ℕ) (w z : F) (a : Fin n → F)
    (pad : 3*n-2 ≤ 2^d) : Buffer n F :=
  if z = 0 then
    let s := ∑ j : Fin n, a j
    Buffer.tabulate fun i =>
      if i.val = 0 then s else a ⟨0,by have := i.isLt; omega⟩
  else
    let mid := toeplitzFFT d w (fun t => z^(-triangle t))
      (fun j => a j*z^(triangle ((j.val : ℤ)+1))) pad
    Buffer.tabulate fun k => z^(triangle (k.val : ℤ))*mid.get k

theorem fft_correct [DecidableEq F] (d : ℕ) {w : F} (z : F) (a : Fin n → F)
    (root : RootOfOrder w (2^d)) (nz : ((2^d : ℕ) : F) ≠ 0)
    (pad : 3*n-2 ≤ 2^d) (k : Fin n) :
    (fft d w z a pad).get k = dft z a k.val := by
  unfold fft
  split
  · rename_i h
    subst z
    rw [Buffer.get_tabulate,zero_transform]
  · rename_i hz
    rw [Buffer.get_tabulate, toeplitzFFT_correct _ root nz]
    unfold toeplitz dft
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show z^(triangle (k.val : ℤ)) *
        (z^(-triangle ((k.val : ℤ)-j.val)) * (a j*z^(triangle ((j.val : ℤ)+1)))) =
        a j * ((z^(triangle (k.val : ℤ)) * z^(triangle ((j.val : ℤ)+1))) *
        z^(-triangle ((k.val : ℤ)-j.val))) by ring]
    rw [← zpow_add₀ hz, ← zpow_add₀ hz, ← sub_eq_add_neg, triangle_identity]
    rw [← Int.natCast_mul,zpow_natCast]

end Chirp
end CLRS.PolynomialFFT
