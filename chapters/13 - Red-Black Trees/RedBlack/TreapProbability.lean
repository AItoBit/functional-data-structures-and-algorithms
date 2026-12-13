import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CLRS.RedBlack.Treap

open Finset
open scoped BigOperators Nat

private theorem extend_perm (a b : Fin 2 ↪ Fin (n+2)) :
    ∃ p : Equiv.Perm (Fin (n+2)), ∀ i, p (a i) = b i := by
  classical
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  let e := ea.symm.trans eb
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (show a i ∈ Set.range a from ⟨i,rfl⟩)]
  change b (ea.symm ⟨a i, _⟩) = b i
  rw [show (⟨a i, _⟩ : Set.range a) = ea i by rfl, Equiv.symm_apply_apply]

def prefixTwo (p : Equiv.Perm (Fin (n+2))) : Fin 2 ↪ Fin (n+2) :=
  (Fin.castLEEmb (by omega : 2 ≤ n+2)).trans p.toEmbedding

private noncomputable def prefixEquiv (a b : Fin 2 ↪ Fin (n+2)) :
    {p // prefixTwo p = a} ≃ {p // prefixTwo p = b} := by
  classical
  let q := Classical.choose (extend_perm a b)
  have he : ∀ i, q (a i) = b i := Classical.choose_spec (extend_perm a b)
  refine ⟨fun p => ⟨p.val.trans q, ?_⟩, fun p => ⟨p.val.trans q.symm, ?_⟩, ?_, ?_⟩
  · apply Function.Embedding.ext
    intro i
    have hh := DFunLike.congr_fun p.property i
    change q (prefixTwo p.val i) = b i
    exact (congrArg q hh).trans (he i)
  · apply Function.Embedding.ext
    intro i
    have hh := DFunLike.congr_fun p.property i
    change q.symm (prefixTwo p.val i) = a i
    rw [hh, ← he, Equiv.symm_apply_apply]
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact q.symm_apply_apply _
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact q.apply_symm_apply _

/-- Among uniformly ordered keys in an interval of n+2 nodes, exactly n!
permutations have the two specified distinct keys as their first two ranks. -/
theorem prefixTwo_card (a : Fin 2 ↪ Fin (n+2)) :
    Fintype.card {p // prefixTwo p = a} = n ! := by
  classical
  have total : Fintype.card (Equiv.Perm (Fin (n+2))) =
      Fintype.card (Fin 2 ↪ Fin (n+2)) * Fintype.card {p // prefixTwo p = a} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (@prefixTwo n)), Fintype.card_sigma]
    trans (∑ b : Fin 2 ↪ Fin (n+2), Fintype.card {p // prefixTwo p = a})
    · apply sum_congr rfl
      intro b _
      exact Fintype.card_congr (prefixEquiv b a)
    · rw [sum_const, card_univ, Nat.nsmul_eq_mul]
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ, Nat.factorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero] at total
  have a2 : 0 < (n+2)*(n+1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left a2
  simp only [Nat.sub_zero, Nat.add_sub_cancel, mul_one] at total
  have sub : n+2-1 = n+1 := by omega
  rw [sub] at total
  calc
    _ = (n+1)*((n+2)*Fintype.card {p // prefixTwo p = a}) := by ac_rfl
    _ = (n+2)*(n+1)*n ! := by simpa only [Nat.mul_assoc] using total.symm

/-- The probability that the interval's first two priorities go to the
designated ordered pair. For a key distance j=n+1 the bound is 1/(j(j+1)). -/
theorem prefixTwo_probability (a : Fin 2 ↪ Fin (n+2)) :
    (Fintype.card {p // prefixTwo p = a} : ℚ) /
      (Fintype.card (Equiv.Perm (Fin (n+2))) : ℚ) =
    1 / (((n : ℚ)+1)*((n : ℚ)+2)) := by
  rw [prefixTwo_card, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hn1 : ((n : ℚ)+1) ≠ 0 := by positivity
  have hn2 : ((n : ℚ)+2) ≠ 0 := by positivity
  field_simp [hf, hn1, hn2]; ring

/-- Sum of the spine-inclusion probabilities for one side of the new key. -/
theorem spine_expectation (m : ℕ) :
    (∑ j ∈ range m, (1 : ℚ) / (((j : ℚ)+1)*((j : ℚ)+2))) =
      1 - 1 / ((m : ℚ)+1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    have hn1 : ((m : ℚ)+1) ≠ 0 := by positivity
    have hn2 : ((m : ℚ)+2) ≠ 0 := by positivity
    rw [show (m : ℚ)+1+1 = (m : ℚ)+2 by ring]
    field_simp [hn1, hn2]; ring

theorem rotation_expectation (l r : ℕ) :
    ((∑ j ∈ range l, (1 : ℚ) / (((j : ℚ)+1)*((j : ℚ)+2))) +
      (∑ j ∈ range r, (1 : ℚ) / (((j : ℚ)+1)*((j : ℚ)+2)))) < 2 := by
  rw [spine_expectation, spine_expectation]
  have hl : (0 : ℚ) < 1 / ((l : ℚ)+1) := div_pos (by decide) (by positivity)
  have hr : (0 : ℚ) < 1 / ((r : ℚ)+1) := div_pos (by decide) (by positivity)
  linarith

end CLRS.RedBlack.Treap
