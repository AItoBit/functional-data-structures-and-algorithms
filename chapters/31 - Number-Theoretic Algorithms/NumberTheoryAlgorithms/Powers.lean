import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace CLRS.NumberTheoryAlgorithms

private def modPowCore (modulus base exponent : ℕ) : ℕ :=
  if h : exponent = 0 then 1 % modulus
  else
    let x := modPowCore modulus base (exponent / 2)
    if exponent % 2 = 0 then (x * x) % modulus
    else ((x * x) % modulus * base) % modulus
termination_by exponent
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem modPowCore_correct (m a e : ℕ) : modPowCore m a e = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modPowCore]
    split
    · simp_all
    · rename_i hn
      have hh := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1 < 2)
      rw [ih _ hh]
      split
      · rename_i parity
        have h : e / 2 + e / 2 = e := by omega
        rw [← Nat.mul_mod, ← Nat.pow_add, h]
      · rename_i parity
        have h : (e / 2 + e / 2).succ = e := by omega
        calc
          _ = (((a ^ (e / 2) * a ^ (e / 2)) % m) * a) % m := by
            rw [Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m]
          _ = (a ^ (e / 2) * a ^ (e / 2) * a) % m := Nat.mod_mul_mod _ _ _
          _ = _ := by rw [← Nat.pow_add, ← Nat.pow_succ, h]

/-- Binary exponentiation. Reducing the base once keeps all subsequent
residues smaller than a positive modulus. Modulus zero gives ordinary powers. -/
def modPow (modulus base exponent : ℕ) : ℕ :=
  modPowCore modulus (base % modulus) exponent

theorem modPow_correct (m a e : ℕ) : modPow m a e = a ^ e % m := by
  rw [modPow, modPowCore_correct]
  exact (Nat.mod_modEq a m).pow e

theorem modPow_lt {m : ℕ} (hm : 0 < m) (a e : ℕ) : modPow m a e < m := by
  rw [modPow_correct]
  exact Nat.mod_lt _ hm

/-- Number of modular multiplications in the positive-exponent recurrence.
The precomputation of the base residue is a separate modular reduction. -/
def modPowMultiplications (e : ℕ) : ℕ :=
  if h : e = 0 then 0
  else modPowMultiplications (e / 2) + (if e % 2 = 0 then 1 else 2)
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem modPow_cost (e : ℕ) : modPowMultiplications e ≤ 2 * (Nat.log 2 e + 1) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modPowMultiplications]
    split
    · exact Nat.zero_le _
    · rename_i he
      by_cases hs : e < 2
      · have he1 : e = 1 := by omega
        rw [he1]
        simp [modPowMultiplications]
      · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
        have hlog : 0 < Nat.log 2 e := by
          exact Nat.le_log_of_pow_le (by decide) (by simpa using Nat.le_of_not_gt hs)
        have hr := ih _ hlt
        rw [Nat.log_div_base] at hr
        split <;> omega

private def modPowRightCore (m a e acc : ℕ) : ℕ :=
  if h : e = 0 then acc
  else
    let acc' := if e % 2 = 0 then acc else (acc * a) % m
    modPowRightCore m ((a * a) % m) (e / 2) acc'
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem modPowRightCore_spec (m a e acc : ℕ) :
    modPowRightCore m a e acc ≡ acc * a ^ e [MOD m] := by
  induction e using Nat.strong_induction_on generalizing a acc with
  | h e ih =>
    rw [modPowRightCore]
    split
    · simp_all [Nat.ModEq]
    · rename_i hn
      have hh := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1 < 2)
      have hm := (Nat.mod_modEq (a * a) m).pow (e / 2)
      split
      · rename_i parity
        refine (ih _ hh _ _).trans ((hm.mul_left acc).trans ?_)
        rw [← Nat.pow_two, ← Nat.pow_mul, show 2 * (e / 2) = e by omega]
      · rename_i parity
        refine (ih _ hh _ _).trans (((Nat.mod_modEq (acc * a) m).mul hm).trans ?_)
        rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_succ',
          show (2 * (e / 2)).succ = e by omega]

private theorem modPowRightCore_lt {m : ℕ} (hm : 0 < m) (a e acc : ℕ) (ha : acc < m) :
    modPowRightCore m a e acc < m := by
  induction e using Nat.strong_induction_on generalizing a acc with
  | h e ih =>
    rw [modPowRightCore]
    split
    · exact ha
    · rename_i hn
      apply ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      split
      · exact ha
      · exact Nat.mod_lt _ hm

/-- Exercise 31.6-2. Scan the bits from least significant to most significant,
conditionally multiply the accumulator, and square the current base. -/
def modPowRight (m a e : ℕ) : ℕ := modPowRightCore m (a % m) e (1 % m)

theorem modPowRight_correct (m a e : ℕ) : modPowRight m a e = a ^ e % m := by
  have he := (modPowRightCore_spec m (a % m) e (1 % m)).trans
    ((Nat.mod_modEq 1 m).mul ((Nat.mod_modEq a m).pow e))
  simp only [one_mul] at he
  change modPowRight m a e ≡ a ^ e [MOD m] at he
  by_cases hm : m = 0
  · subst m
    simpa [Nat.ModEq] using he
  · have hp := Nat.pos_of_ne_zero hm
    have hl := modPowRightCore_lt hp (a % m) e (1 % m) (Nat.mod_lt _ hp)
    change modPowRight m a e < m at hl
    change modPowRight m a e % m = a ^ e % m at he
    rwa [Nat.mod_eq_of_lt hl] at he

/- Figure 31.4. The example uses a composite modulus. -/
#guard modPow 561 7 560 == 1
#guard modPowRight 561 7 560 == 1

private theorem primePower_gcd_one {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬(p : ℤ) ∣ a) : Int.gcd ((p : ℤ) ^ k) a = 1 := by
  rw [Int.gcd, Int.natAbs_pow, Int.natAbs_natCast]
  apply (hp.coprime_pow_of_not_dvd ?_).symm
  exact fun h => ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

/-- Theorem 31.34. An odd prime power has only the two trivial square roots
of one. The proof works with arbitrary integer representatives. -/
theorem squareRootsOne_primePower {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {x : ℤ} (h : x ^ 2 ≡ 1 [ZMOD (p : ℤ) ^ k]) :
    (x ≡ 1 [ZMOD (p : ℤ) ^ k]) ∨ (x ≡ -1 [ZMOD (p : ℤ) ^ k]) := by
  have hh := Int.modEq_iff_dvd.mp h.symm
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring] at hh
  by_cases hm : (p : ℤ) ∣ x - 1
  · have hn : ¬(p : ℤ) ∣ x + 1 := by
      intro hyp
      have hd := Int.dvd_sub hyp hm
      rw [show x + 1 - (x - 1) = 2 by omega] at hd
      have hd' := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((2 : ℕ) : ℤ) from hd)
      exact (Nat.not_le_of_lt hp2) (Nat.le_of_dvd (by decide) hd')
    left
    apply Int.ModEq.symm
    exact Int.modEq_iff_dvd.mpr (Int.dvd_of_dvd_mul_left_of_gcd_one hh (primePower_gcd_one hp hn))
  · right
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hh (primePower_gcd_one hp hm)

end CLRS.NumberTheoryAlgorithms
