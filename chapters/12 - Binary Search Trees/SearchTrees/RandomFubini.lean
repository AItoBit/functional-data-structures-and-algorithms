import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CLRS.SearchTrees.RandomFubini

open scoped BigOperators

noncomputable def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card Ω

theorem mean_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (v : ℝ) :
    mean (fun _ : Ω => v) = v := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_comm, hn]

theorem mean_le {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x))
  exact_mod_cast Nat.zero_le _

theorem mean_prod_left {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Γ]
    (f : Ω → ℝ) : mean (fun u : Ω × Γ => f u.1) = mean f := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card Ω : ℝ), mul_div_mul_left _ _ hn]

theorem mean_prod_right {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    (f : Γ → ℝ) : mean (fun u : Ω × Γ => f u.2) = mean f := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  exact mul_div_mul_left _ _ hn

theorem mean_equiv {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (e : Ω ≃ Γ) (f : Γ → ℝ) : mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [Fintype.card_congr e, e.sum_comp]

theorem mean_sigma_uniform {I : Type*} [Fintype I] {Ω : I → Type*}
    [∀ i, Fintype (Ω i)] (c : ℕ) (_hc : 0 < c)
    (card : ∀ i, Fintype.card (Ω i) = c) (f : ∀ i, Ω i → ℝ) :
    mean (fun u : Sigma Ω => f u.1 u.2) = mean (fun i => mean (f i)) := by
  classical
  simp only [mean, Fintype.sum_sigma, Fintype.card_sigma, card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm (c : ℝ)]

theorem mean_prod_pair {Ω Γ Δ : Type*} [Fintype Ω] [Fintype Γ] [Fintype Δ]
    [Nonempty Ω] [Nonempty Γ] [Nonempty Δ] (f : Γ → ℝ) (g : Δ → ℝ) :
    mean (fun u : Ω × (Γ × Δ) => f u.2.1 + g u.2.2) = mean f + mean g := by
  rw [mean_prod_right (Ω := Ω) (fun u : Γ × Δ => f u.1 + g u.2), mean_add, mean_prod_left, mean_prod_right]

end CLRS.SearchTrees.RandomFubini
