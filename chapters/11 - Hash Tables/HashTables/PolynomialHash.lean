import HashTables.Universal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.ZMod

/-! The polynomial family from Exercise 11.3-6. -/
namespace CLRS.HashTables.PolynomialHash

open Finset Polynomial
open scoped BigOperators
variable {F : Type*} [Field F] {n : ℕ}

noncomputable def encoding (xs : Fin n → F) : F[X] :=
  ∑ i : Fin n, monomial i.val (xs i)

theorem encoding_coeff (xs : Fin n → F) (i : Fin n) : (encoding xs).coeff i = xs i := by
  classical
  rw [encoding, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro j _ hn
    exact if_neg (fun E => hn (Fin.ext E))
  · simp

theorem encoding_injective : Function.Injective (encoding (F := F) (n := n)) := by
  intro xs ys h
  funext i
  rw [← encoding_coeff xs i, h, encoding_coeff]

theorem encoding_diff_degree (xs ys : Fin n → F) :
    (encoding xs - encoding ys).natDegree ≤ n - 1 := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub, encoding, encoding, finset_sum_coeff, finset_sum_coeff]
  have zero (f : Fin n → F) : ∑ j : Fin n, (monomial j.val (f j)).coeff i = 0 := by
    apply sum_eq_zero
    intro j _
    simp [coeff_monomial, show j.val ≠ i by have := j.isLt; omega]
  rw [zero xs, zero ys, sub_zero]

def hash (b : F) (xs : Fin n → F) : F :=
  ∑ i : Fin n, xs i * b ^ i.val

theorem hash_eq_eval (b : F) (xs : Fin n → F) : hash b xs = (encoding xs).eval b := by
  simp [hash, encoding, eval_finset_sum]

theorem collision_count [Fintype F] [DecidableEq F] (xs ys : Fin n → F) (hn : xs ≠ ys) :
    Universal.collisions hash xs ys ≤ n - 1 := by
  classical
  have hp : encoding xs - encoding ys ≠ 0 :=
    sub_ne_zero.mpr (fun e => hn (encoding_injective e))
  let p := encoding xs - encoding ys
  have hsub : univ.filter (fun b => hash b xs = hash b ys) ⊆ p.roots.toFinset := by
    intro b hb
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, eval_sub, ← hash_eq_eval, ← hash_eq_eval,
      sub_eq_zero]
    exact (mem_filter.mp hb).2
  exact ((card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' p).trans (encoding_diff_degree xs ys))

theorem modular_epsilon_universal (p n : ℕ) [Fact p.Prime] :
    Universal.EpsilonUniversal (hash (F := ZMod p) (n := n)) ((n - 1 : ℕ) / (p : ℝ)) := by
  intro xs ys hne
  have h := collision_count xs ys hne
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [ZMod.card, div_mul_cancel₀ _ hp]
  exact_mod_cast h

end CLRS.HashTables.PolynomialHash
