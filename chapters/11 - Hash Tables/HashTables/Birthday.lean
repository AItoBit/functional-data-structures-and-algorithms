import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.CardEmbedding

open scoped BigOperators

namespace CLRS.HashTables.Perfect

/-- Under uniform hashing the independent first probe addresses form a uniform
vector in `Fin n → Fin m`. Avoiding the first collision means it is injective. -/
noncomputable def noCollision (n m : ℕ) : ℝ :=
  Fintype.card (Fin n ↪ Fin m) / (m : ℝ)^n

theorem noCollision_uniform (n m : ℕ) :
    noCollision n m =
      (((Finset.univ : Finset (Fin n → Fin m)).filter
        (fun f => Function.Injective f)).card : ℝ) / Fintype.card (Fin n → Fin m) := by
  classical
  have count : (Finset.univ.filter (fun f : Fin n → Fin m => Function.Injective f)).card =
      Fintype.card (Fin n ↪ Fin m) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
    · intro f hf; exact Finset.mem_univ _
    · intro f hf g hg e; exact congrArg DFunLike.coe e
    · intro f _
      exact ⟨f, by simp [f.injective], by ext; rfl⟩
  rw [count, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, noCollision]

theorem noCollision_exact (n m : ℕ) :
    noCollision n m = (m.descFactorial n : ℝ) / (m : ℝ)^n := by
  simp [noCollision, Fintype.card_embedding_eq]

theorem noCollision_overfull {n m : ℕ} (hmn : m < n) :
    noCollision n m = 0 := by
  rw [noCollision_exact, Nat.descFactorial_eq_zero_iff_lt.mpr hmn]
  simp

private theorem descending_product (m n : ℕ) :
    m.descFactorial n = ∏ i ∈ Finset.range n, (m - i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.descFactorial, Finset.prod_range_succ, ih, mul_comm]
theorem noCollision_product {n m : ℕ} (h : n ≤ m) (hm : 0 < m) :
    noCollision n m = ∏ i ∈ Finset.range n, (1 - (i : ℝ) / m) := by
  rw [noCollision_exact, descending_product, Nat.cast_prod]
  rw [show (m : ℝ)^n = ∏ _i ∈ Finset.range n, (m : ℝ) by simp, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans h)]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [sub_div, div_self hm']

theorem noCollision_exponential {n m : ℕ} (hm : 0 < m) :
    noCollision n m ≤ Real.exp (-((n : ℝ) * (n - 1)) / (2 * m)) := by
  by_cases hn : n ≤ m
  · rw [noCollision_product hn hm]
    calc
      _ ≤ ∏ i ∈ Finset.range n, Real.exp (-(i : ℝ) / m) := by
        apply Finset.prod_le_prod
        · intro i hi
          have him : (i : ℝ) ≤ m := by exact_mod_cast ((Finset.mem_range.mp hi).le.trans hn)
          have hm' : (0 : ℝ) < m := by exact_mod_cast hm
          exact sub_nonneg.mpr ((div_le_iff₀ hm').mpr (by simpa using him))
        · intro i _
          simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(i : ℝ) / m)
      _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        simp_rw [neg_div, div_eq_mul_inv, ← neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
        have sum : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * (n - 1) := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, Nat.cast_succ]
            have h := ih (by omega)
            nlinarith
        rw [show -(n : ℝ) * (n - 1) = -((n : ℝ) * (n - 1)) by ring, ← sum]
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        (field_simp; ring)
  · rw [noCollision_overfull (by omega)]
    exact (Real.exp_pos _).le

end CLRS.HashTables.Perfect
