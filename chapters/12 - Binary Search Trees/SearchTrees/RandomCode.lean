import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Fin

namespace CLRS.SearchTrees.RandomHeight

open Finset
open scoped BigOperators Nat

/-- A rank-order code consists of the root rank, the interleaving positions
for its left subtree, and the two recursive rank orders. -/
def Code (n : ℕ) : Type :=
  match n with
  | 0 => Unit
  | n+1 => Σ i : Fin (n+1), Fin (n.choose i) × (Code i × Code i.rev)
termination_by n
decreasing_by exact i.isLt; exact i.rev.isLt

def Code.step (n : ℕ) :
    Code (n+1) ≃ (Σ i : Fin (n+1), Fin (n.choose i) × (Code i × Code i.rev)) :=
  Equiv.cast (by rw [Code])

def Code.zero : Code 0 ≃ Unit := Equiv.cast (by rw [Code])

noncomputable def codeFintype (n : ℕ) : Fintype (Code n) :=
  match n with
  | 0 => Fintype.ofEquiv _ Code.zero.symm
  | n+1 => by
      letI (i : Fin (n+1)) : Fintype (Code i) := codeFintype i
      exact Fintype.ofEquiv _ (Code.step n).symm
termination_by n
decreasing_by all_goals exact i.isLt

noncomputable instance (n : ℕ) : Fintype (Code n) := codeFintype n

theorem rev_val (n : ℕ) (i : Fin (n+1)) : i.rev.val = n - i := by
  simp only [Fin.val_rev]
  omega

theorem card_code (n : ℕ) : Fintype.card (Code n) = n ! := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [Fintype.card_congr Code.zero]; rfl
    | succ n =>
      rw [Fintype.card_congr (Code.step n), Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      have fib (i : Fin (n+1)) :
          n.choose i * (Fintype.card (Code i) * Fintype.card (Code i.rev)) = n ! := by
        rw [ih _ i.isLt, ih _ i.rev.isLt, rev_val, ← Nat.mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)
      simp only [fib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
      rfl

instance (n : ℕ) : Nonempty (Code n) :=
  Fintype.card_pos_iff.mp (by rw [card_code]; exact Nat.factorial_pos n)

theorem code_fiber_card (n : ℕ) (i : Fin (n+1)) :
    Fintype.card (Fin (n.choose i) × (Code i × Code i.rev)) = n ! := by
  simp only [Fintype.card_prod, Fintype.card_fin, card_code, rev_val, ← Nat.mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)

theorem shuffle_nonempty {n : ℕ} (i : Fin (n+1)) : Nonempty (Fin (n.choose i)) :=
  ⟨⟨0, Nat.choose_pos (Nat.le_of_lt_succ i.isLt)⟩⟩

/-- Exercise 12.4-1, the hockey-stick identity used in the height proof. -/
theorem hockey_stick (n : ℕ) :
    ∑ i ∈ range n, (i+3).choose 3 = (n+3).choose 4 := by
  cases n with
  | zero => decide
  | succ n => simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nat.sum_range_add_choose n 3

end CLRS.SearchTrees.RandomHeight
