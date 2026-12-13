import MaximumFlow.Network
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CLRS.MaximumFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The indicator matrix of the directed arcs having positive capacity. -/
def arcIndicator (c : Matrix V ℤ) : Matrix V ℤ :=
  fun u v => if 0 < c u v then 1 else 0

/-- The number of positive-capacity arcs crossing a cut in its forward direction. -/
def cutArcCount (c : Matrix V ℤ) (S : Finset V) : ℤ := cutCapacity (arcIndicator c) S

def cutScale (V : Type*) [Fintype V] : ℤ := (Fintype.card V : ℤ) * Fintype.card V + 1

/-- Encode capacity and arc count in a single integral capacity. -/
def tieBreakCapacity (c : Matrix V ℤ) : Matrix V ℤ :=
  fun u v => cutScale V * c u v + arcIndicator c u v

theorem cutArcCount_bounds (c : Matrix V ℤ) (S : Finset V) :
    0 ≤ cutArcCount c S ∧ cutArcCount c S < cutScale V := by
  have low : ∀ u v, 0 ≤ arcIndicator c u v := by
    intro u v
    unfold arcIndicator
    split <;> omega
  have high : ∀ u v, arcIndicator c u v ≤ 1 := by
    intro u v
    unfold arcIndicator
    split <;> omega
  have card (T : Finset V) : (T.card : ℤ) ≤ Fintype.card V := by
    exact_mod_cast T.card_le_univ
  have inner (u : V) : (∑ v ∈ Finset.univ \ S, arcIndicator c u v) ≤ (Fintype.card V : ℤ) :=
    calc
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V) \ S, (1 : ℤ) := Finset.sum_le_sum (fun v _ => high u v)
      _ = ((Finset.univ \ S).card : ℤ) := by simp
      _ ≤ _ := card _
  constructor
  · exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => low u v))
  · have bound : cutArcCount c S ≤ (Fintype.card V : ℤ) * Fintype.card V :=
      calc
        _ ≤ ∑ _u ∈ S, (Fintype.card V : ℤ) := Finset.sum_le_sum (fun u _ => inner u)
        _ = (S.card : ℤ) * Fintype.card V := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (card S) (Int.natCast_nonneg _)
    unfold cutScale
    omega

theorem tieBreak_cut_eq (c : Matrix V ℤ) (S : Finset V) :
    cutCapacity (tieBreakCapacity c) S = cutScale V * cutCapacity c S + cutArcCount c S := by
  simp only [cutCapacity, tieBreakCapacity, cutArcCount, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq V] in
theorem tieBreak_nonneg {c : Matrix V ℤ} (capacity : ∀ u v, 0 ≤ c u v) (u v : V) :
    0 ≤ tieBreakCapacity c u v := by
  have scale : 0 ≤ cutScale V := by
    unfold cutScale
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by decide)
  unfold tieBreakCapacity arcIndicator
  refine add_nonneg (mul_nonneg scale (capacity u v)) ?_
  split <;> omega

/-- Exercise 26.2-13. Every transformed minimum cut minimizes the original
capacity, and among tied cuts it minimizes the count of crossing arcs. -/
theorem tieBreak_minCut (c : Matrix V ℤ) {s t : V} {S : Finset V}
    (opt : ∀ T : Finset V, s ∈ T → t ∉ T →
      cutCapacity (tieBreakCapacity c) S ≤ cutCapacity (tieBreakCapacity c) T) :
    ∀ T : Finset V, s ∈ T → t ∉ T →
      cutCapacity c S ≤ cutCapacity c T ∧
        (cutCapacity c S = cutCapacity c T → cutArcCount c S ≤ cutArcCount c T) := by
  intro T hs ht
  have order := opt T hs ht
  rw [tieBreak_cut_eq, tieBreak_cut_eq] at order
  have ⟨smallS, largeS⟩ := cutArcCount_bounds c S
  have ⟨smallT, largeT⟩ := cutArcCount_bounds c T
  have scale : 0 ≤ cutScale V := by omega
  constructor
  · by_contra! h
    have crossed := mul_le_mul_of_nonneg_left (show cutCapacity c T + 1 ≤ cutCapacity c S by omega) scale
    rw [mul_add,mul_one] at crossed
    omega
  · intro eq
    rw [eq] at order
    omega

end CLRS.MaximumFlow
