import NPCompleteness.GraphReductions
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic

open scoped BigOperators
namespace CLRS.NPCompleteness

def Hamiltonian {n : ℕ} (G : Graph (Fin (n+1))) : Prop :=
  ∃ p : Equiv.Perm (Fin (n+1)), ∀ i, G.edge (p i) (p (i+1)) = true

def tourCost {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℕ)
    (p : Equiv.Perm (Fin (n+1))) : ℕ :=
  ∑ i, w (p i) (p (i+1))

def hamiltonWeights {n : ℕ} (G : Graph (Fin (n+1))) (u v : Fin (n+1)) : ℕ :=
  if G.edge u v then 1 else 2

theorem hamilton_to_tour {n : ℕ} (G : Graph (Fin (n+1))) :
    Hamiltonian G ↔ ∃ p, tourCost (hamiltonWeights G) p ≤ n+1 := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,by simp [tourCost,hamiltonWeights,h]⟩
  · rintro ⟨p,h⟩
    refine ⟨p,fun i => ?_⟩
    have nonneg (j : Fin (n+1)) :
        0 ≤ hamiltonWeights G (p j) (p (j+1))-1 := Nat.zero_le _
    have decomp (j : Fin (n+1)) :
        hamiltonWeights G (p j) (p (j+1)) =
          1+(hamiltonWeights G (p j) (p (j+1))-1) := by
      unfold hamiltonWeights
      split <;> decide
    unfold tourCost at h
    have decompSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => decomp j)
    rw [decompSum] at h
    rw [Finset.sum_add_distrib] at h
    rw [← Finset.card_eq_sum_ones,Finset.card_univ,Fintype.card_fin] at h
    have each := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
    cases e : G.edge (p i) (p (i+1)) with
    | true => rfl
    | false =>
      have z : hamiltonWeights G (p i) (p (i+1))-1 = 1 := by simp [hamiltonWeights,e]
      change hamiltonWeights G (p i) (p (i+1))-1 ≤ (∑ j, (hamiltonWeights G (p j) (p (j+1))-1)) at each
      rw [z] at each
      omega

/-- Schedules with individual deadlines D and profit equal to duration
give the subset-sum decision at threshold D. -/
theorem subset_sum_deadline {ι : Type} [DecidableEq ι] (duration : ι → ℕ)
    (available : Finset ι) (D : ℕ) :
    (∃ J ⊆ available, ∑ j ∈ J, duration j = D) ↔
      ∃ J ⊆ available, (∑ j ∈ J, duration j) ≤ D ∧ D ≤ ∑ j ∈ J, duration j := by
  constructor
  · rintro ⟨J,h,e⟩
    exact ⟨J,h,e.le,e.ge⟩
  · rintro ⟨J,h,l,g⟩
    exact ⟨J,h,le_antisymm l g⟩

end CLRS.NPCompleteness
