import Prob.Hiring

/-! # Finite rank assignments and the minimum hiring cost -/

namespace CLRS.Prob.Hiring
open Finset

/-- Assign a rank by counting candidates strictly beaten. This turns the
order derived in 5.1-1 into the rank bijection used by the algorithm. -/
theorem rank_assignment {α : Type*} [Fintype α] (beats : α → α → Prop)
    (h : IsStrictTotalOrder α beats) :
    ∃ r : α ≃ Fin (Fintype.card α), ∀ a b, beats a b ↔ r b < r a := by
  classical
  let losers (a : α) := univ.filter (beats a)
  have miss (a : α) : a ∉ losers a := by
    simp [losers, IsIrrefl.irrefl (r:=beats)]
  have small (a : α) : (losers a).card < Fintype.card α := by
    rw [← card_univ]
    exact card_lt_card (ssubset_def.mpr
      ⟨subset_univ _, fun hs => miss a (hs (mem_univ _))⟩)
  let r (a : α) : Fin (Fintype.card α) := ⟨(losers a).card, small a⟩
  have lt (a b : α) (hab : beats a b) : r b < r a := by
    apply card_lt_card
    refine ssubset_def.mpr ⟨?_, fun hs => miss b (hs (mem_filter.mpr ⟨mem_univ _,hab⟩))⟩
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, IsTrans.trans a b x hab (mem_filter.mp hx).2⟩
  have inj : Function.Injective r := by
    intro a b e
    rcases IsTrichotomous.trichotomous (lt:=beats) a b with hab | h | hba
    · exact False.elim ((lt a b hab).ne e.symm)
    · exact h
    · exact False.elim ((lt b a hba).ne e)
  refine ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Fintype.card_fin _).symm⟩), fun a b => ⟨lt a b, ?_⟩⟩
  intro e
  change r b < r a at e
  rcases IsTrichotomous.trichotomous (lt:=beats) a b with hab | h | hba
  · exact hab
  · exact False.elim (e.ne (congrArg r h.symm))
  · exact False.elim (lt_asymm e (lt b a hba))

theorem best_case {n : ℕ} (ci ch : ℝ) (hc : 0 ≤ ch) (σ : Ranks (n+1)) :
    ci * ((n:ℝ)+1) + ch ≤ cost ci ch σ ∧
    cost ci ch (Fin.revPerm : Ranks (n+1)) = ci * ((n:ℝ)+1) + ch := by
  have hm : hires (Fin.revPerm : Ranks (n+1)) = 1 :=
    decreasing _ (fun _ _ h => Fin.rev_lt_rev.mpr h)
  have lo : 1 ≤ (hires σ : ℝ) := by
    exact_mod_cast (show 1 ≤ hires σ from (hire_bounds _ (Nat.succ_pos n)).1)
  unfold cost
  rw [hm, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_one]
  exact ⟨add_le_add le_rfl (le_mul_of_one_le_right hc lo), rfl⟩

end CLRS.Prob.Hiring
