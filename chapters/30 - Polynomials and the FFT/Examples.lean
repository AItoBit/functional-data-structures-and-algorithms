import PolynomialFFT
import Mathlib.Algebra.Field.ZMod

open CLRS.PolynomialFFT
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- info: [14, 10, 10, 4, 8, 11, 13, 15] -/
#guard_msgs in
#eval ((radixFFT 3 (9 : ZMod 17) modularFixture).data.map ZMod.val).toList

/-- info: [0, 5, 3, 7, 7, 2, 1, 6] -/
#guard_msgs in
#eval ((radixInverse 3 (9 : ZMod 17) (radixFFT 3 9 modularFixture).get).data.map ZMod.val).toList

/-- info: [14, 10, 10, 4, 8, 11, 13, 15] -/
#guard_msgs in
#eval ((Iterative.fft 3 (9 : ZMod 17) modularFixture).map ZMod.val).toList

/-- info: [14, 10, 10, 4, 8, 11, 13, 15] -/
#guard_msgs in
#eval ((Frequency.fft 3 (9 : ZMod 17) modularFixture).data.map ZMod.val).toList

/-- The coefficient-domain multiplication from Exercise 30.1-1. -/
example (x : ℤ) :
    (7*x^3-x^2+x-10)*(8*x^3-6*x+3) =
      56*x^6-8*x^5-34*x^4-53*x^3-9*x^2+63*x-30 := by ring
