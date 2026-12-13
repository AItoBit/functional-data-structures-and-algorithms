import RedBlack.TreapMirror
import RedBlack.TreapProbability
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

namespace CLRS.RedBlack.Treap

open Finset
open scoped BigOperators

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

theorem inorder_key_order {t : Tree κ π} (h : Valid t) :
    (inorder t).Pairwise (fun a b => a.1 < b.1) := by
  induction t with
  | empty => simp [inorder]
  | node l x r hl hr =>
    rw [inorder, List.pairwise_append, List.pairwise_cons]
    refine ⟨hl h.1, ⟨h.2.2.2.1, hr h.2.1⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.2.2.1 a ha
    · exact (h.2.2.1 a ha).trans (h.2.2.2.1 b hb)

theorem inorder_nodup {t : Tree κ π} (h : Valid t) : (inorder t).Nodup :=
  (inorder_key_order h).imp (fun hlt => fun he => (lt_irrefl _ (he ▸ hlt)))

omit [LinearOrder κ] [LinearOrder π] in
theorem rightItems_sublist (t : Tree κ π) : List.Sublist (rightItems t) (inorder t) := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    exact (hr.cons₂ x).trans (List.sublist_append_right (inorder l) (x :: inorder r))

omit [LinearOrder π] in
theorem rightOfLeft_sublist (k : κ) (t : Tree κ π) : List.Sublist (rightOfLeft k t) (inorder t) := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    simp only [rightOfLeft, inorder]
    split
    · exact (rightItems_sublist l).trans (List.sublist_append_left (inorder l) (x :: inorder r))
    · split
      · exact hl.trans (List.sublist_append_left (inorder l) (x :: inorder r))
      · exact (hr.cons x).trans (List.sublist_append_right (inorder l) (x :: inorder r))

private theorem list_length_indicators {A : Type*} [DecidableEq A] (l : List A) (nd : l.Nodup)
    {m : ℕ} (keys : Fin m ↪ A) (cover : ∀ a ∈ l, a ∈ Set.range keys) :
    (l.length : ℚ) = ∑ j : Fin m, if keys j ∈ l then 1 else 0 := by
  classical
  have E : (univ.filter (fun j => keys j ∈ l)).image keys = l.toFinset := by
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hj
    · intro ha
      obtain ⟨j,rfl⟩ := cover a ha
      exact ⟨j,ha,rfl⟩
  have ca := congrArg Finset.card E
  rw [card_image_of_injective _ keys.injective, List.toFinset_card_of_nodup nd] at ca
  rw [← sum_filter]
  simp [ca]

noncomputable def qmean {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ o, f o) / Fintype.card Ω

private theorem qmean_sum {Ω I : Type*} [Fintype Ω] [Fintype I] (f : Ω → I → ℚ) :
    qmean (fun o => ∑ i, f o i) = ∑ i, qmean (fun o => f o i) := by
  unfold qmean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem qmean_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℚ) :
    qmean (fun o => f o + g o) = qmean f + qmean g := by
  unfold qmean
  rw [sum_add_distrib, add_div]

/-- The expected rotation count for actual insertions over finite tapes.
The two probability laws are the local relative-order marginals counted by
prefixTwo_probability, indexed outward from the inserted key. -/
theorem expected_rotations {Ω : Type*} [Fintype Ω] {l r : ℕ}
    (old : Ω → Tree κ π) (v : Ω → Entry κ π)
    (below : ∀ _ : Ω, Fin l ↪ Entry κ π) (above : ∀ _ : Ω, Fin r ↪ Entry κ π)
    (valid : ∀ o, Valid (old o))
    (key_fresh : ∀ o z, z ∈ inorder (old o) → (v o).1 ≠ z.1)
    (priority_fresh : ∀ o z, z ∈ inorder (old o) → (v o).2 ≠ z.2)
    (coverBelow : ∀ o z, z ∈ rightOfLeft (v o).1 (insert (v o) (old o)).1 →
      z ∈ Set.range (below o))
    (coverAbove : ∀ o z, z ∈ leftOfRight (v o).1 (insert (v o) (old o)).1 →
      z ∈ Set.range (above o))
    (probBelow : ∀ i : Fin l,
      qmean (fun o => if below o i ∈ rightOfLeft (v o).1 (insert (v o) (old o)).1 then 1 else 0) =
        1 / (((i.val : ℚ) + 1) * ((i.val : ℚ) + 2)))
    (probAbove : ∀ i : Fin r,
      qmean (fun o => if above o i ∈ leftOfRight (v o).1 (insert (v o) (old o)).1 then 1 else 0) =
        1 / (((i.val : ℚ) + 1) * ((i.val : ℚ) + 2))) :
    qmean (fun o => (insert (v o) (old o)).2.2) =
      (1 - 1 / ((l : ℚ)+1)) + (1 - 1 / ((r : ℚ)+1)) := by
  have eq o :
      ((insert (v o) (old o)).2.2 : ℚ) =
      (∑ i : Fin l, if below o i ∈ rightOfLeft (v o).1 (insert (v o) (old o)).1 then 1 else 0) +
      (∑ i : Fin r, if above o i ∈ leftOfRight (v o).1 (insert (v o) (old o)).1 then 1 else 0) := by
    let t := (insert (v o) (old o)).1
    have tv : Valid t := insert_valid (v o) (old o) (valid o) (key_fresh o) (priority_fresh o)
    have ndL := (rightOfLeft_sublist (v o).1 t).nodup (inorder_nodup tv)
    have ndR : (leftOfRight (v o).1 t).Nodup :=
      (@rightOfLeft_sublist κᵒᵈ π _ (v o).1 (mirror t)).nodup
        (inorder_nodup (mirror_valid tv))
    rw [rotations_spines (v o) (old o) (valid o) (key_fresh o), spineSum_lists, Nat.cast_add]
    rw [list_length_indicators _ ndL _ (coverBelow o), list_length_indicators _ ndR _ (coverAbove o)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      by_cases h : below o i ∈ rightOfLeft (v o).1 t <;> simp [h, t]
    · apply sum_congr rfl
      intro i _
      by_cases h : above o i ∈ leftOfRight (v o).1 t <;> simp [h, t]
  simp_rw [eq]
  rw [qmean_add, qmean_sum, qmean_sum]
  simp_rw [probBelow, probAbove]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / (((j : ℚ)+1)*((j : ℚ)+2))),
    Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / (((j : ℚ)+1)*((j : ℚ)+2))),
    spine_expectation, spine_expectation]

end CLRS.RedBlack.Treap
