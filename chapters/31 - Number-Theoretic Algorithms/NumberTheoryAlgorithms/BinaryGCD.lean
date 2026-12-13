import NumberTheoryAlgorithms.Euclid
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log

namespace CLRS.NumberTheoryAlgorithms

theorem gcd_both_even {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    a.gcd b = 2 * (a/2).gcd (b/2) := by
  conv_lhs => rw [show a = 2*(a/2) by omega, show b = 2*(b/2) by omega]
  exact Nat.gcd_mul_left 2 (a/2) (b/2)

theorem gcd_even_odd {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 ≠ 0) :
    a.gcd b = (a/2).gcd b := by
  have hc : Nat.gcd 2 b = 1 := Nat.coprime_two_left.mpr ((Nat.odd_iff).mpr (by omega))
  conv_lhs => rw [show a = 2*(a/2) by omega]
  exact Nat.gcd_mul_right_left_of_gcd_eq_one hc

theorem gcd_odd_sub {a b : ℕ} (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0) (h : b ≤ a) :
    a.gcd b = ((a-b)/2).gcd b := by
  have e := gcd_even_odd (a := a-b) (b := b) (by omega) hb
  rwa [Nat.gcd_sub_self_left h] at e

/-- Stein's algorithm. The second component counts its recursive reduction steps. -/
def binaryGCD (a b : ℕ) : ℕ × ℕ :=
  if a = 0 then (b,0)
  else if b = 0 then (a,0)
  else if a % 2 = 0 then
    if b % 2 = 0 then
      let r := binaryGCD (a/2) (b/2)
      (2*r.1,r.2+1)
    else
      let r := binaryGCD (a/2) b
      (r.1,r.2+1)
  else if b % 2 = 0 then
    let r := binaryGCD a (b/2)
    (r.1,r.2+1)
  else if b ≤ a then
    let r := binaryGCD ((a-b)/2) b
    (r.1,r.2+1)
  else
    let r := binaryGCD a ((b-a)/2)
    (r.1,r.2+1)
termination_by a+b
decreasing_by all_goals omega

theorem binaryGCD_correct (a b : ℕ) : (binaryGCD a b).1 = a.gcd b := by
  rw [binaryGCD]
  split <;> try simp_all
  split <;> try simp_all
  split
  · rename_i ae
    split
    · rename_i be
      rw [gcd_both_even ae be]
      exact congrArg (2*·) (binaryGCD_correct (a/2) (b/2))
    · rename_i bo
      rw [gcd_even_odd ae bo]
      exact binaryGCD_correct (a/2) b
  · rename_i ao
    split
    · rename_i be
      rw [Nat.gcd_comm a b, gcd_even_odd be ao, Nat.gcd_comm]
      exact binaryGCD_correct a (b/2)
    · rename_i bo
      split
      · rename_i le
        rw [gcd_odd_sub ao bo le]
        exact binaryGCD_correct ((a-b)/2) b
      · rename_i lt
        rw [Nat.gcd_comm a b, gcd_odd_sub bo ao (by omega), Nat.gcd_comm]
        exact binaryGCD_correct a ((b-a)/2)
termination_by a+b
decreasing_by all_goals omega

def bitLength (a : ℕ) : ℕ := if a = 0 then 0 else Nat.log 2 a + 1

theorem bitLength_mono {a b : ℕ} (h : a ≤ b) : bitLength a ≤ bitLength b := by
  by_cases ha : a = 0
  · simp [bitLength, ha]
  · have hb : b ≠ 0 := by omega
    simpa [bitLength, ha, hb] using Nat.log_mono_right (b := 2) h

theorem bitLength_half {a : ℕ} (ha : a ≠ 0) : bitLength (a/2) < bitLength a := by
  by_cases h : a/2 = 0
  · simp [bitLength, h, ha]
  · have hh : 2 ≤ a := by omega
    rw [bitLength, bitLength, if_neg h, if_neg ha, Nat.log_of_one_lt_of_le (b := 2) (by decide) hh]
    omega

theorem binaryGCD_steps_bound (a b : ℕ) :
    (binaryGCD a b).2 ≤ bitLength a + bitLength b := by
  rw [binaryGCD]
  split <;> try simp
  split <;> try simp
  rename_i ha hb
  split
  · split
    · have h := binaryGCD_steps_bound (a/2) (b/2)
      have la := bitLength_half ha
      have lb := bitLength_half hb
      dsimp
      omega
    · have h := binaryGCD_steps_bound (a/2) b
      have la := bitLength_half ha
      dsimp
      omega
  · split
    · have h := binaryGCD_steps_bound a (b/2)
      have lb := bitLength_half hb
      dsimp
      omega
    · split
      · have h := binaryGCD_steps_bound ((a-b)/2) b
        have lo := bitLength_mono (show (a-b)/2 ≤ a/2 by omega)
        have hi := bitLength_half ha
        dsimp
        omega
      · have h := binaryGCD_steps_bound a ((b-a)/2)
        have lo := bitLength_mono (show (b-a)/2 ≤ b/2 by omega)
        have hi := bitLength_half hb
        dsimp
        omega
termination_by a+b
decreasing_by all_goals omega

end CLRS.NumberTheoryAlgorithms
