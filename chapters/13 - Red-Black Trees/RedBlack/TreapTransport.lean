import Mathlib.Tactic.Positivity
import RedBlack.TreapOrder
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CLRS.RedBlack.Treap

open scoped BigOperators

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

/-- Search recurses down only one branch. The second component counts inspected
nodes. -/
def search (k : κ) : Tree κ π → Option (Entry κ π) × ℕ
  | .empty => (none, 0)
  | .node l x r =>
    if k = x.1 then (some x, 1)
    else
      let out := if k < x.1 then search k l else search k r
      (out.1, out.2 + 1)

omit [LinearOrder π] in
theorem search_cost (k : κ) (t : Tree κ π) :
    (search k t).2 ≤ height t := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    by_cases same : k = x.1
    · simp [search, same, height]
    · by_cases less : k < x.1
      · simp only [search, if_neg same, if_pos less, height]
        exact Nat.succ_le_succ (hl.trans (le_max_left ..))
      · simp only [search, if_neg same, if_neg less, height]
        exact Nat.succ_le_succ (hr.trans (le_max_right ..))

theorem insert_search_cost (v : Entry κ π) (t : Tree κ π)
    (fresh : ∀ z ∈ inorder t, v.1 ≠ z.1) :
    (insert v t).2.1 = (search v.1 t).2 := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    have ne := fresh x (mem_node.mpr (Or.inr (Or.inl rfl)))
    by_cases h : v.1 < x.1
    · simp only [insert, search, if_neg ne, if_pos h,
        hl (fun z hz => fresh z (mem_node.mpr (Or.inl hz)))]
    · simp only [insert, search, if_neg ne, if_neg h,
        hr (fun z hz => fresh z (mem_node.mpr (Or.inr (Or.inr hz))))]

noncomputable def expected {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ o, f o) / Fintype.card Ω

theorem expected_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ o, f o ≤ g o) :
    expected f ≤ expected g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun o _ => h o)) (by positivity)

theorem expected_rank_transport {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (e : Ω ≃ Γ) (arrive : Ω → List (Entry κ π)) (sorted : Γ → List (Entry κ π))
    (same : ∀ o a, a ∈ arrive o ↔ a ∈ sorted (e o))
    (ka : ∀ o, (arrive o).Pairwise (fun a b => a.1 ≠ b.1))
    (pa : ∀ o, (arrive o).Pairwise (fun a b => a.2 ≠ b.2))
    (ks : ∀ s, (sorted s).Pairwise (fun a b => a.1 ≠ b.1))
    (ordered : ∀ s, (sorted s).Pairwise (fun a b => a.2 < b.2))
    (observe : Tree κ π → ℝ) :
    expected (fun o => observe (build (fun v t => (insert v t).1) .empty (arrive o))) =
      expected (fun s => observe (build plain .empty (sorted s))) := by
  have eq (o : Ω) := priority_order (arrive o) (sorted (e o)) (same o) (ka o) (pa o) (ks _) (ordered _)
  simp_rw [eq]
  unfold expected
  rw [Fintype.card_congr e, e.sum_comp (fun s => observe (build plain .empty (sorted s)))]

omit [LinearOrder κ] [LinearOrder π] in
theorem size_height (t : Tree κ π) : size t + 1 ≤ 2 ^ height t := by
  induction t with
  | empty => simp [size, height]
  | node l x r hl hr =>
    have a : 2 ^ height l ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have b : 2 ^ height r ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by decide) (le_max_right ..)
    simp only [size, height, pow_succ]
    omega

omit [LinearOrder κ] [LinearOrder π] in
theorem height_lower (t : Tree κ π) : Nat.log 2 (size t + 1) ≤ height t := by
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega)
    ((size_height t).trans_lt (by simp [pow_succ])))

omit [LinearOrder π] in
theorem expected_search_upper {Ω : Type*} [Fintype Ω] (t : Ω → Tree κ π) (k : κ) :
    expected (fun o => ((search k (t o)).2 : ℝ)) ≤
      expected (fun o => (height (t o) : ℝ)) :=
  expected_mono (fun o => by exact_mod_cast search_cost k (t o))

theorem expected_insert_upper {Ω : Type*} [Fintype Ω] (t : Ω → Tree κ π) (v : Entry κ π) :
    expected (fun o => ((insert v (t o)).2.1 + (insert v (t o)).2.2 : ℝ)) ≤
      expected (fun o => 2 * (height (t o) : ℝ)) := by
  apply expected_mono
  intro o
  have hw := insert_work v (t o)
  have hc : (insert v (t o)).2.1 + (insert v (t o)).2.2 ≤ 2 * height (t o) := by omega
  exact_mod_cast hc

end CLRS.RedBlack.Treap
