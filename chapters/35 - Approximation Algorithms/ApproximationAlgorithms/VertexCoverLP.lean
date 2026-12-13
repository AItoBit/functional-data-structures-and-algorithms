import ApproximationAlgorithms.VertexCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace CLRS.ApproximationAlgorithms.VertexCover

variable {V R : Type} [DecidableEq V] [Fintype V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def Relaxed (E : List (Edge V)) (x : V → R) : Prop :=
  (∀ v, 0 ≤ x v) ∧ (∀ e ∈ E, 1 ≤ x e.1 + x e.2)

def Rounded (x : V → R) : Finset V :=
  Finset.univ.filter (fun v => 1 ≤ 2*x v)

def weight (w : V → R) (C : Finset V) : R := ∑ v ∈ C, w v

def fractionalWeight (w x : V → R) : R := ∑ v, w v*x v

def indicator (C : Finset V) (v : V) : R := if v ∈ C then 1 else 0

theorem indicator_feasible {C : Finset V} {E : List (Edge V)} (hc : Covers C E) :
    Relaxed E (indicator (R := R) C) := by
  constructor
  · intro v
    unfold indicator
    split <;> norm_num
  · intro e he
    rcases hc e he with h | h
    · simp [indicator,h]
      split <;> norm_num
    · simp [indicator,h]
      split <;> norm_num

theorem indicator_weight (w : V → R) (C : Finset V) :
    fractionalWeight w (indicator C) = weight w C := by
  unfold fractionalWeight weight indicator
  simp only [mul_ite,mul_one,mul_zero, ← Finset.sum_filter]
  congr 1
  ext v
  simp

theorem rounded_cover {E : List (Edge V)} {x : V → R} (h : Relaxed E x) :
    Covers (Rounded x) E := by
  intro e he
  have y := h.2 e he
  simp only [Rounded,Finset.mem_filter,Finset.mem_univ,true_and]
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  linarith [lt_of_not_ge hl,lt_of_not_ge hr]

theorem rounded_weight (w x : V → R) (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, 0 ≤ x v) :
    weight w (Rounded x) ≤ 2 * fractionalWeight w x := by
  unfold weight fractionalWeight
  calc
    (∑ v ∈ Rounded x, w v) ≤ ∑ v ∈ Rounded x, 2 * (w v*x v) := by
      apply Finset.sum_le_sum
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      have bound := mul_le_mul_of_nonneg_left h (hw v)
      simpa only [mul_one,← mul_assoc,mul_comm (w v) 2] using bound
    _ ≤ 2 * ∑ v, w v*x v := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          mul_nonneg (hw v) (hx v))) (by norm_num)

theorem weighted_two_approx {E : List (Edge V)} (w x : V → R) (hw : ∀ v, 0 ≤ w v)
    (hx : Relaxed E x) (hopt : ∀ y, Relaxed E y → fractionalWeight w x ≤ fractionalWeight w y)
    (C : Finset V) (hc : Covers C E) :
    Covers (Rounded x) E ∧ weight w (Rounded x) ≤ 2 * weight w C := by
  have h := hopt (indicator C) (indicator_feasible hc)
  rw [indicator_weight] at h
  exact ⟨rounded_cover hx,(rounded_weight w x hw hx.1).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))⟩

/-- Coordinatewise clipping preserves feasibility for the relaxation. -/
theorem clamp_feasible {E : List (Edge V)} {x : V → R} (hx : Relaxed E x) :
    Relaxed E (fun v => min 1 (x v)) := by
  constructor
  · intro v
    exact le_min (by norm_num) (hx.1 v)
  · intro e he
    have h := hx.2 e he
    change 1 ≤ min 1 (x e.1) + min 1 (x e.2)
    by_cases h1 : x e.1 ≤ 1
    · by_cases h2 : x e.2 ≤ 1
      · simpa [min_eq_right h1,min_eq_right h2] using h
      · rw [min_eq_right h1,min_eq_left (le_of_not_ge h2)]
        linarith [hx.1 e.1]
    · rw [min_eq_left (le_of_not_ge h1)]
      linarith [show 0 ≤ min 1 (x e.2) from le_min (by norm_num) (hx.1 e.2)]

theorem positive_weight_optimum_bounded {E : List (Edge V)} {x w : V → R}
    (hw : ∀ v, 0 < w v) (hx : Relaxed E x)
    (hopt : ∀ y, Relaxed E y → fractionalWeight w x ≤ fractionalWeight w y) :
    ∀ v, x v ≤ 1 := by
  intro v
  by_contra h
  have h' : 1 < x v := lt_of_not_ge h
  have hlt : fractionalWeight w (fun z => min 1 (x z)) < fractionalWeight w x := by
    apply Finset.sum_lt_sum
    · intro z hz
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw z).le
    · exact ⟨v,Finset.mem_univ _,mul_lt_mul_of_pos_left
        (by change min 1 (x v) < x v; rwa [min_eq_left h'.le]) (hw v)⟩
  exact (not_le_of_gt hlt) (hopt _ (clamp_feasible hx))

end CLRS.ApproximationAlgorithms.VertexCover
