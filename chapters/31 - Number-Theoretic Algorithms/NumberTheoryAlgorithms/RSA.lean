import NumberTheoryAlgorithms.Powers
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

namespace CLRS.NumberTheoryAlgorithms

/-- Euler's theorem: the exponent that counts the units fixes every unit. -/
theorem euler_nat {a n : ℕ} (h : a.Coprime n) : a ^ n.totient ≡ 1 [MOD n] := by
  by_cases hn : n = 0
  · subst n
    simp
  · letI : NeZero n := ⟨hn⟩
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime a h
    have hu : u ^ n.totient = 1 := by
      rw [← ZMod.card_units_eq_totient]
      exact pow_card_eq_one
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_one]
    exact congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) hu

theorem fermat_nat {a p : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  simpa only [Nat.totient_prime hp] using euler_nat ((hp.coprime_iff_not_dvd.mpr ha).symm)

theorem power_one_mod_prime {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    a ^ (1 + (p - 1) * k) ≡ a [MOD p] := by
  by_cases hd : p ∣ a
  · have h := (Nat.modEq_zero_iff_dvd.mpr hd).pow (1 + (p - 1) * k)
    simpa [zero_pow (show 1 + (p - 1) * k ≠ 0 by omega)] using
      h.trans (show 0 ^ (1 + (p - 1) * k) ≡ a [MOD p] by
        simpa [zero_pow (show 1 + (p - 1) * k ≠ 0 by omega)] using
          (Nat.modEq_zero_iff_dvd.mpr hd : a ≡ 0 [MOD p]).symm)
  · rw [pow_add, pow_one, pow_mul]
    simpa using ((fermat_nat hp hd).pow k).mul_left a

theorem rsa_totient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).totient = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
    Nat.totient_prime hq]

/-- Every residue is recovered, including messages divisible by either prime. -/
theorem rsa_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a k : ℕ) :
    a ^ (1 + ((p - 1) * (q - 1)) * k) ≡ a [MOD p * q] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)).mp
  constructor
  · rw [Nat.mul_assoc]
    exact power_one_mod_prime hp a _
  · rw [Nat.mul_comm (p - 1) (q - 1), Nat.mul_assoc]
    exact power_one_mod_prime hq a _

/-- The private exponent produced as the least residue of the inverse. -/
def rsaPrivateExponent (p q e : ℕ) : ℕ :=
  ((e : ZMod ((p - 1) * (q - 1)))⁻¹).val

theorem rsaPrivateExponent_correct {p q e : ℕ}
    (h : e.Coprime ((p - 1) * (q - 1))) :
    e * rsaPrivateExponent p q e ≡ 1 [MOD (p - 1) * (q - 1)] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv h

theorem rsa_apply_apply {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpos : 0 < e * d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) (a : ℕ) :
    modPow (p * q) (modPow (p * q) a e) d = a % (p * q) := by
  have hdvd := (Nat.modEq_iff_dvd' (show 1 ≤ e * d by omega)).mp hed.symm
  obtain ⟨k, hk⟩ := hdvd
  have exponent_eq : e * d = 1 + ((p - 1) * (q - 1)) * k := by omega
  have step : modPow (p * q) a e ≡ a ^ e [MOD p * q] :=
    (modPow_correct _ _ _).symm ▸ Nat.mod_modEq _ _
  rw [modPow_correct]
  exact (step.pow d).trans (by rw [← pow_mul, exponent_eq]; exact rsa_power hp hq hpq a k)

theorem rsa_inverse {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpos : 0 < e * d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) {a : ℕ}
    (ha : a < p * q) :
    modPow (p * q) (modPow (p * q) a e) d = a ∧
    modPow (p * q) (modPow (p * q) a d) e = a := by
  refine ⟨(rsa_apply_apply hp hq hpq hpos hed a).trans (Nat.mod_eq_of_lt ha), ?_⟩
  have hs : 0 < d * e := by simpa only [Nat.mul_comm d e] using hpos
  have he : d * e ≡ 1 [MOD (p - 1) * (q - 1)] := by simpa only [Nat.mul_comm d e] using hed
  exact (rsa_apply_apply hp hq hpq hs he a).trans (Nat.mod_eq_of_lt ha)

theorem rsa_private_inverse_both {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : e.Coprime ((p - 1) * (q - 1))) {a : ℕ} (ha : a < p * q) :
    modPow (p * q) (modPow (p * q) a e) (rsaPrivateExponent p q e) = a ∧
    modPow (p * q) (modPow (p * q) a (rsaPrivateExponent p q e)) e = a := by
  have p2 := hp.two_le
  have q2 := hq.two_le
  have hφ : 1 < (p - 1) * (q - 1) := by
    by_cases h : p = 2
    · have hqgt : 2 < q := by omega
      simpa [h] using (show 1 < q - 1 by omega)
    · have hlo := Nat.mul_le_mul (show 2 ≤ p - 1 by omega) (show 1 ≤ q - 1 by omega)
      omega
  have hex := rsaPrivateExponent_correct (p := p) (q := q) he
  have hprod : 0 < e * rsaPrivateExponent p q e := by
    by_contra hn
    have hz : e * rsaPrivateExponent p q e = 0 := by omega
    change e * rsaPrivateExponent p q e % ((p - 1) * (q - 1)) =
      1 % ((p - 1) * (q - 1)) at hex
    rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt hφ] at hex
    contradiction
  exact rsa_inverse hp hq hpq hprod hex ha

theorem orderOf_unit_dvd_totient {n : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) :
    orderOf a ∣ n.totient := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

/-- Exercise 31.6-3 computes an inverse by modular exponentiation when the
totient is known. -/
theorem inverse_via_totient {a n : ℕ} (hn : 0 < n) (ha : a.Coprime n) :
    a * modPow n a (n.totient - 1) ≡ 1 [MOD n] := by
  have ht := Nat.totient_pos.mpr hn
  have hm : modPow n a (n.totient - 1) ≡ a ^ (n.totient - 1) [MOD n] :=
    (modPow_correct _ _ _).symm ▸ Nat.mod_modEq _ _
  apply (hm.mul_left a).trans
  rw [Nat.mul_comm, ← Nat.pow_succ, show (n.totient - 1).succ = n.totient by omega]
  exact euler_nat ha

/- Exercise 31.7-1. -/
#guard rsaPrivateExponent 11 29 3 == 187

#guard modPow 319 100 3 == 254

/-- Theorem 31.33. A primitive root is a unit with order equal to the full
group size, so powers agree exactly when the exponents agree modulo that size. -/
theorem primitive_power_iff {n : ℕ} (g : (ZMod n)ˣ) (hg : orderOf g = n.totient)
    (x y : ℕ) :
    (↑g : ZMod n) ^ x = (↑g : ZMod n) ^ y ↔ x ≡ y [MOD n.totient] := by
  rw [← hg, ← pow_eq_pow_iff_modEq (x := g)]
  constructor
  · intro h
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using h
  · intro h
    exact congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) h

/-- Bounded reference search for the first exponent with residue one. -/
def searchOrder (n a bound : ℕ) : Option ℕ :=
  (List.range' 1 bound).find? fun e => modPow n a e == 1 % n

theorem searchOrder_spec {n a bound e : ℕ} (h : searchOrder n a bound = some e) :
    0 < e ∧ e ≤ bound ∧ a ^ e ≡ 1 [MOD n] ∧
      ∀ j, 0 < j → j < e → ¬a ^ j ≡ 1 [MOD n] := by
  unfold searchOrder at h
  obtain ⟨hit, mem, minimal⟩ := List.find?_range'_eq_some.mp h
  rw [List.mem_range'_1] at mem
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simpa only [modPow_correct, beq_iff_eq, Nat.ModEq] using hit
  · intro j hj hje heq
    have hm := minimal j hj hje
    have he : modPow n a j == 1 % n := beq_iff_eq.mpr ((modPow_correct n a j).trans heq)
    simpa [he] using hm

/-- Bounded reference search for a discrete logarithm, starting at exponent zero. -/
def searchIndex (n g a bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun e => modPow n g e == a % n

/- Exercise 31.6-1. The order ten of 2 certifies it as the least generator,
since the only smaller positive residue, 1, has order one. -/
#guard ((List.range' 1 10).map fun a => searchOrder 11 a 10) ==
  [some 1, some 10, some 5, some 5, some 5, some 10, some 10, some 10, some 5, some 2]

#guard ((List.range' 1 10).map fun a => searchIndex 11 2 a 10) ==
  [some 0, some 1, some 8, some 2, some 4, some 9, some 7, some 3, some 6, some 5]

end CLRS.NumberTheoryAlgorithms
