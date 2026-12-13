import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace CLRS.NumberTheoryAlgorithms

/-- Euclid's quotient-remainder recurrence, including the zero-input cases. -/
def euclid (a b : ℕ) : ℕ :=
  if h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem euclid_correct (a b : ℕ) : euclid a b = a.gcd b := by
  rw [euclid]
  split
  · simp_all
  · rw [euclid_correct b (a % b), Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

structure Bezout where
  d : ℕ
  x : ℤ
  y : ℤ
  deriving Repr, DecidableEq

/-- Run extended Euclid with natural inputs and signed coefficients. -/
def extendedEuclid (a b : ℕ) : Bezout :=
  if h : b = 0 then ⟨a, 1, 0⟩
  else
    let r := extendedEuclid b (a % b)
    ⟨r.d, r.y, r.x - (a / b : ℕ) * r.y⟩
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem extendedEuclid_gcd (a b : ℕ) : (extendedEuclid a b).d = a.gcd b := by
  rw [extendedEuclid]
  split
  · simp_all
  · rw [extendedEuclid_gcd b (a % b), Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

theorem extendedEuclid_bezout (a b : ℕ) :
    (extendedEuclid a b).d = a * (extendedEuclid a b).x + b * (extendedEuclid a b).y := by
  rw [extendedEuclid]
  split
  · simp
  · have hm : ((a % b : ℕ) : ℤ) + (b : ℤ) * (a / b : ℕ) = a := by
      exact_mod_cast Nat.mod_add_div a b
    change ((extendedEuclid b (a%b)).d : ℤ) =
      (a : ℤ) * (extendedEuclid b (a%b)).y +
        (b : ℤ) * ((extendedEuclid b (a%b)).x - (a/b : ℕ) * (extendedEuclid b (a%b)).y)
    rw [extendedEuclid_bezout b (a % b), ← hm]
    ring
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

def euclidSteps (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else euclidSteps b (a % b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem mod_lt_half (a b : ℕ) (h : 0 < b) (hab : b ≤ a) : 2 * (a % b) < a := by
  have hr := Nat.mod_lt a h
  by_cases hab' : 2*b ≤ a
  · omega
  · have hq : a / b = 1 := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le h).mpr (by simpa using hab)
    have := Nat.mod_add_div a b
    rw [hq, mul_one] at this
    omega

end CLRS.NumberTheoryAlgorithms
