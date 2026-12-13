import ComputationalGeometry.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace CLRS.ComputationalGeometry

noncomputable def polarPoint (r θ : ℝ) : Point ℝ := (r*Real.cos θ,r*Real.sin θ)

theorem signed_angle_cross (r s θ φ : ℝ) :
    orient (0,0) (polarPoint r θ) (polarPoint s φ) = r*s*Real.sin (φ-θ) := by
  unfold orient polarPoint
  simp only [sub_zero,Real.sin_sub]
  ring

/-- Only the shorter signed separation matters. The first ray is clockwise
from the second when the latter is reached by a positive angle below π. -/
theorem signed_angle_cross_pos {r s θ φ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (lo : 0 < φ-θ) (hi : φ-θ < Real.pi) :
    0 < orient (0,0) (polarPoint r θ) (polarPoint s φ) := by
  rw [signed_angle_cross]
  exact mul_pos (mul_pos hr hs) (Real.sin_pos_of_pos_of_lt_pi lo hi)

theorem signed_angle_cross_neg {r s θ φ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (lo : -Real.pi < φ-θ) (hi : φ-θ < 0) :
    orient (0,0) (polarPoint r θ) (polarPoint s φ) < 0 := by
  rw [signed_angle_cross]
  exact mul_neg_of_pos_of_neg (mul_pos hr hs) (Real.sin_neg_of_neg_of_neg_pi_lt hi lo)

theorem signed_angle_cross_sign {r s θ φ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (lo : -Real.pi < φ-θ) (hi : φ-θ < Real.pi) :
    (0 < orient (0,0) (polarPoint r θ) (polarPoint s φ) ↔ 0 < φ-θ) ∧
    (orient (0,0) (polarPoint r θ) (polarPoint s φ) < 0 ↔ φ-θ < 0) := by
  constructor
  · refine ⟨fun h => ?_, fun h => signed_angle_cross_pos hr hs h hi⟩
    rcases lt_trichotomy (φ-θ) 0 with lt | eq | gt
    · exact (not_lt_of_gt (signed_angle_cross_neg hr hs lo lt) h).elim
    · rw [signed_angle_cross,eq,Real.sin_zero,mul_zero] at h
      exact (lt_irrefl _ h).elim
    · exact gt
  · refine ⟨fun h => ?_, fun h => signed_angle_cross_neg hr hs lo h⟩
    rcases lt_trichotomy (φ-θ) 0 with lt | eq | gt
    · exact lt
    · rw [signed_angle_cross,eq,Real.sin_zero,mul_zero] at h
      exact (lt_irrefl _ h).elim
    · exact (not_lt_of_gt (signed_angle_cross_pos hr hs gt hi) h).elim

end CLRS.ComputationalGeometry
