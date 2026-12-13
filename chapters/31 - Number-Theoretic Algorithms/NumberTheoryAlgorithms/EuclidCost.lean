import NumberTheoryAlgorithms.BinaryGCD
import Mathlib.Data.Nat.Fib.Basic

namespace CLRS.NumberTheoryAlgorithms

/-- Lamé's consecutive Fibonacci lower bounds for the inputs to Euclid. -/
theorem lame_lower (k a b : ℕ) (hab : b ≤ a) (h : k+1 ≤ euclidSteps a b) :
    Nat.fib (k+2) ≤ a ∧ Nat.fib (k+1) ≤ b := by
  have hb : b ≠ 0 := by
    intro hz
    subst b
    rw [euclidSteps, dif_pos rfl] at h
    omega
  induction k generalizing a b with
  | zero =>
    change 1 ≤ a ∧ 1 ≤ b
    omega
  | succ k ih =>
    rw [euclidSteps, dif_neg hb] at h
    have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have rn : a%b ≠ 0 := by
      intro eq
      rw [eq,euclidSteps,dif_pos rfl] at h
      omega
    obtain ⟨bf,rf⟩ := ih b (a%b) hr.le (by omega) rn
    have hq : 1 ≤ a/b := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hab)
    have hm : b ≤ b*(a/b) := by simpa using Nat.mul_le_mul_left b hq
    have hd := Nat.mod_add_div a b
    have hs : Nat.fib (k+1)+Nat.fib (k+2) ≤ a := by omega
    exact ⟨by rw [Nat.fib_add_two (n := k+1)]; exact hs, bf⟩

/-- A long-division budget in which each quotient digit costs one divisor word
of bit operations. For a zero quotient this model charges one scan. -/
def divisionBudget (a b : ℕ) : ℕ := max 1 (bitLength (a/b)) * bitLength b

def euclidBitBudget (a b : ℕ) : ℕ :=
  if hb : b = 0 then 0
  else divisionBudget a b + euclidBitBudget b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

theorem division_budget_drop {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    divisionBudget a b ≤
      2 * (bitLength a * bitLength b - bitLength b * bitLength (a%b)) := by
  have ha : a ≠ 0 := by omega
  have qpos : 0 < a/b := Nat.div_pos h hb
  have ha0 : bitLength (a%b) ≤ bitLength (a/2) :=
    bitLength_mono (by have := mod_lt_half a b hb h; omega)
  have decrease : bitLength (a%b) < bitLength a := ha0.trans_lt (bitLength_half ha)
  have logq : Nat.log 2 (a/b) ≤ bitLength a - bitLength (a%b) := by
    by_cases hr : a%b = 0
    · have hqle : a/b ≤ a := Nat.div_le_self _ _
      have logle := Nat.log_mono_right (b := 2) hqle
      simpa [bitLength, hr, ha] using logle.trans (Nat.le_succ _)
    · have power : 2^(Nat.log 2 (a/b) + Nat.log 2 (a%b)) ≤ a := by
        rw [pow_add]
        have h₁ := Nat.pow_log_le_self 2 qpos.ne'
        have h₂ := Nat.pow_log_le_self 2 hr
        have hmul := Nat.mul_le_mul h₁ h₂
        have rr : a%b ≤ b := (Nat.mod_lt _ hb).le
        have qr := Nat.mul_le_mul_left (a/b) rr
        have mod := Nat.mod_add_div a b
        rw [Nat.mul_comm b (a/b)] at mod
        exact hmul.trans (qr.trans (by omega))
      have hh := Nat.le_log_of_pow_le (b := 2) (by decide) power
      simp only [bitLength, if_neg hr, if_neg ha]
      omega
  have bound : max 1 (bitLength (a/b)) ≤ 2*(bitLength a-bitLength (a%b)) := by
    rw [show bitLength (a/b) = Nat.log 2 (a/b)+1 by simp [bitLength, qpos.ne']]
    omega
  unfold divisionBudget
  rw [Nat.mul_comm (bitLength b) (bitLength (a%b)), ← Nat.sub_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ bound

theorem euclid_bit_budget_bound (a b : ℕ) (h : b ≤ a) :
    euclidBitBudget a b ≤ 2 * bitLength a * bitLength b := by
  rw [euclidBitBudget]
  split
  · exact Nat.zero_le _
  · rename_i hn
    have hp : 0 < b := Nat.pos_of_ne_zero hn
    have hr := Nat.mod_lt a hp
    have step := division_budget_drop hp h
    have tail := euclid_bit_budget_bound b (a%b) hr.le
    have mono : bitLength b * bitLength (a%b) ≤ bitLength a * bitLength b := by
      rw [Nat.mul_comm (bitLength a)]
      exact Nat.mul_le_mul_left _ (bitLength_mono (hr.le.trans h))
    rw [Nat.mul_sub] at step
    rw [Nat.mul_assoc] at tail ⊢
    omega
termination_by b
decreasing_by exact Nat.mod_lt _ hp

end CLRS.NumberTheoryAlgorithms
