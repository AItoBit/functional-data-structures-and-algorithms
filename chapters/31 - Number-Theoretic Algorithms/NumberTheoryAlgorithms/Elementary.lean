import NumberTheoryAlgorithms.Congruence
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Group.Units.Equiv

namespace CLRS.NumberTheoryAlgorithms

theorem remainder_of_sum (a b : ℕ) (h : b < a) : (a+b) % a = b := by
  rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem arbitrarily_large_primes (n : ℕ) : ∃ p, n < p ∧ p.Prime :=
  Nat.exists_infinite_primes (n+1)

theorem coprime_below_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hle : k < p) :
    k.Coprime p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro dv
  exact (not_le_of_gt hle) (Nat.le_of_dvd hk dv)

theorem reduced_congruence {a b x y : ℤ} (h : a ∣ b) (hxy : x ≡ y [ZMOD b]) :
    x ≡ y [ZMOD a] :=
  Int.ModEq.of_dvd h hxy

theorem reduced_remainder {a b x : ℤ} (h : a ∣ b) : x % b % a = x % a :=
  Int.emod_emod_of_dvd x h

theorem binomial_mod_prime (p : ℕ) (h : p.Prime) (a b : ℤ) :
    ((a+b)^p ≡ a^p+b^p [ZMOD (p : ℤ)]) := by
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  push_cast
  simpa using add_pow_prime_eq h (a : ZMod p) (b : ZMod p)

theorem gcd_add_multiple (a n k : ℤ) : Int.gcd (a+k*n) n = Int.gcd a n := by
  apply Nat.dvd_antisymm
  · have hn : (Int.gcd (a+k*n) n : ℤ) ∣ n := Int.gcd_dvd_right
    have ha : (Int.gcd (a+k*n) n : ℤ) ∣ a + k*n := Int.gcd_dvd_left
    have hd := Int.dvd_sub ha (dvd_mul_of_dvd_right hn k)
    rw [show a + k*n - k*n = a by ring] at hd
    exact_mod_cast Int.dvd_coe_gcd hd hn
  · have hn : (Int.gcd a n : ℤ) ∣ n := Int.gcd_dvd_right
    have ha : (Int.gcd a n : ℤ) ∣ a := Int.gcd_dvd_left
    exact_mod_cast Int.dvd_coe_gcd (Int.dvd_add ha (dvd_mul_of_dvd_right hn k)) hn

open scoped BigOperators

/-- Prime-powered factorizations encoded by finitely supported multiplicities.
The support lists exactly the distinct primes having positive exponents. -/
theorem unique_prime_factorization (n : ℕ) (hn : n ≠ 0) :
    ∃! f : ℕ →₀ ℕ, (∀ p ∈ f.support, p.Prime) ∧ f.prod (fun p e => p^e) = n := by
  refine ⟨n.factorization, ⟨?_,Nat.factorization_prod_pow_eq_self hn⟩, ?_⟩
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (by simpa using hp)
  · intro f hf
    exact (Nat.eq_factorization_iff hn hf.1).mpr hf.2

section Group
variable {G : Type} [Group G] [Fintype G]

/-- Every nonempty multiplicatively closed subset of a finite group has an
induced subgroup structure. -/
theorem finite_closed_subgroup (S : Set G) (hne : S.Nonempty)
    (closed : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  classical
  have powmem (a : G) (ha : a ∈ S) (n : ℕ) : a^(n+1) ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact closed _ ih _ ha
  have one : (1 : G) ∈ S := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos a).ne'
    rw [← pow_orderOf_eq_one a, hk]
    exact powmem a ha k
  refine ⟨{
    carrier := S
    one_mem' := one
    mul_mem' := fun ha hb => closed _ ha _ hb
    inv_mem' := ?_ },rfl⟩
  intro a ha
  by_cases h : orderOf a = 1
  · have h' := (orderOf_eq_one_iff).mp h
    simpa [h'] using one
  · have ht : 1 < orderOf a := by have := orderOf_pos a; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show orderOf a - 1 ≠ 0 by omega)
    have hpow : a^(k+1) = a⁻¹ := by
      rw [← show orderOf a - 1 = k + 1 from hk, pow_sub a (by omega), pow_orderOf_eq_one, pow_one, one_mul]
    exact hpow ▸ powmem a ha k

theorem group_order_dvd (a : G) : orderOf a ∣ Fintype.card G := orderOf_dvd_card

omit [Fintype G] in
theorem generated_order (a : G) : Nat.card (Subgroup.zpowers a) = orderOf a :=
  Nat.card_zpowers a

omit [Fintype G] in
theorem group_power_period (a : G) (i j : ℤ) :
    a^i = a^j ↔ i ≡ j [ZMOD (orderOf a : ℤ)] := zpow_eq_zpow_iff_modEq

theorem group_cardinality_power (a : G) : a^Fintype.card G = 1 := pow_card_eq_one

end Group

theorem units_card_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.totient (p^(k+1)) = p^k*(p-1) := Nat.totient_prime_pow_succ hp k

/-- Left multiplication by a unit is a permutation of the unit group. -/
def unitMultiplication (n : ℕ) (a : (ZMod n)ˣ) : Equiv.Perm (ZMod n)ˣ :=
  Equiv.mulLeft a

end CLRS.NumberTheoryAlgorithms
