import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! # The worst-case comparison lower bound

A heap sorter accesses keys through ordered comparisons and exchanges.
The comparison tree argument applies to every such sorter. The proof
requires correctness only on input permutations of the same distinct keys.
-/

open Filter Real Asymptotics Finset
namespace CLRS.Heap.Sort.Comparison
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
def sortBy {n : ℕ} (p : Fin n → ℕ) : Order n := Tuple.sort p
/-- A comparison can adapt to all previous answers. -/
inductive Tree (n : ℕ) where
  | leaf (σ : Order n)
  | ask (i j : Fin n) (yes no : Tree n)

variable {n : ℕ}

def eval (p : Fin n → ℕ) : Tree n → Order n × ℕ
  | .leaf σ => (σ,0)
  | .ask i j l r =>
    let ans := if p i ≤ p j then eval p l else eval p r
    (ans.1,ans.2+1)

/-- Permutations appearing at leaves reached within a comparison budget. -/
def accessible : Tree n → ℕ → Finset (Order n)
  | .leaf σ, _ => {σ}
  | .ask _ _ _ _, 0 => ∅
  | .ask _ _ l r, h+1 => accessible l h ∪ accessible r h

theorem capacity (D : Tree n) (h : ℕ) : (accessible D h).card ≤ 2^h := by
  induction D generalizing h with
  | leaf => simp [accessible]; exact Nat.one_le_pow h _ (by decide)
  | ask i j l r il ir =>
    cases h with
    | zero => simp [accessible]
    | succ h =>
      rw [accessible, pow_succ, Nat.mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add (il _) (ir _))

theorem mem (p : Fin n → ℕ) (D : Tree n) (h : ℕ) (ht : (eval p D).2 ≤ h) :
    (eval p D).1 ∈ accessible D h := by
  induction D generalizing h with
  | leaf => simp [eval, accessible]
  | ask i j l r il ir =>
    cases h with
    | zero => simp [eval] at ht
    | succ h =>
      simp only [eval, accessible, mem_union, Nat.succ_le_succ_iff] at ht ⊢
      split_ifs at ht ⊢
      · exact Or.inl (il _ ht)
      · exact Or.inr (ir _ ht)

/-- Every distinct ordering occurs already on keys below n³. Correct
sorting and a uniform comparison budget force n! ≤ 2^h. -/
theorem factorial_bound (D : Tree n) (h : ℕ)
    (correct : ∀ p : Fin n → ℕ, Function.Injective p → (∀ i, p i < n^3) →
      Monotone (p ∘ (eval p D).1) ∧ (eval p D).2 ≤ h) :
    n.factorial ≤ 2^h := by
  have all : accessible D h = univ := by
    apply eq_univ_of_forall
    intro σ
    let p : Fin n → ℕ := fun i => (σ.symm i).val
    have hi : Function.Injective p := fun _ _ e => σ.symm.injective (Fin.ext e)
    have small (i : Fin n) : p i < n^3 :=
      (σ.symm i).isLt.trans_le (Nat.le_self_pow (by decide) _)
    obtain ⟨hs,ht⟩ := correct p hi small
    have unique (τ : Order n) (hm : Monotone (p ∘ τ)) : τ = sortBy p := by
      apply Tuple.eq_sort_iff.mpr
      exact ⟨hm,fun i j a e => False.elim (a.ne (τ.injective (hi e)))⟩
    have sorted : Monotone (p ∘ σ) := by
      intro i j e
      simpa only [Function.comp_apply,p,Equiv.symm_apply_apply] using (show i.val ≤ j.val from e)
    rw [unique σ sorted, ← unique _ hs]
    exact mem p D h ht
  have cap := capacity D h
  simpa [all,Order,Fintype.card_perm] using cap

theorem information (n : ℕ) (hn : 9 ≤ n) :
    n * logb 2 n ≤ 6 * logb 2 n.factorial := by
  let m := n / 2
  have hnm : n ≤ 3*m := by unfold m; omega
  have hc' : (m+1)^m ≤ n.factorial := calc
    _ ≤ m.factorial * (m+1)^m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (m+m).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ n.factorial := Nat.factorial_le (by unfold m; omega)
  have hb : (1:ℝ) < 2 := by norm_num
  have a : (n:ℝ) ≤ 3*m := by exact_mod_cast hnm
  have b : (n:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
  have c : ((m:ℝ)+1)^m ≤ n.factorial := by exact_mod_cast hc'
  have e := logb_le_logb_of_le hb (by positivity) b
  have f := logb_le_logb_of_le hb (by positivity) c
  rw [logb_pow,Nat.cast_ofNat] at e
  rw [logb_pow] at f
  have g : 0 ≤ logb 2 n := logb_nonneg hb (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (3*(m:ℝ)) * (2 * logb 2 (m+1)) := mul_le_mul a e g (by positivity)
    _ = 6 * (m * logb 2 (m+1)) := by ring
    _ ≤ 6 * logb 2 n.factorial := by gcongr

theorem factorial_log {n h : ℕ} (hn : 9 ≤ n) (hc : n.factorial ≤ 2^h) :
    n * logb 2 n ≤ 6 * (h:ℝ) := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hi : (n.factorial:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast hc
  have e := logb_le_logb_of_le hb (by positivity) hi
  rw [logb_pow, logb_self_eq_one hb, mul_one] at e
  exact (information n hn).trans (mul_le_mul_of_nonneg_left e (by norm_num))

/-- The worst-case comparison charge in §5.3 is Ω(n log n). -/
theorem sorting_lower (D : ∀ n : ℕ, Tree n) (h : ℕ → ℕ)
    (correct : ∀ (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, p i < n^3) →
      Monotone (p ∘ (eval p (D n)).1) ∧ (eval p (D n)).2 ≤ h n) :
    (fun n : ℕ => n * logb 2 n) =O[atTop] (fun n => (h n:ℝ)) := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_ge_atTop 9] with n hn
  have g : 0 ≤ logb 2 n := logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact factorial_log hn (factorial_bound _ _ (correct n))

end CLRS.Heap.Sort.Comparison
