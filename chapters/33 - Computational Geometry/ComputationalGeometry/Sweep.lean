import ComputationalGeometry.SweepSlabs
import ComputationalGeometry.Segments

namespace CLRS.ComputationalGeometry.Sweep

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem onSegment_iff_graph (s : Segment K) (p : Point K) :
    OnSegment s.left s.right p ↔ s.Supports p.1 ∧ s.height p.1 = p.2 := by
  have dx : 0 < s.right.1-s.left.1 := sub_pos.mpr s.increasing
  constructor
  · rintro ⟨u,uz,uo,rfl⟩
    constructor
    · change s.left.1 ≤ s.left.1+u*(s.right.1-s.left.1) ∧
        s.left.1+u*(s.right.1-s.left.1) ≤ s.right.1
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg uz dx.le)
      · nlinarith [mul_nonneg (sub_nonneg.mpr uo) dx.le]
    · unfold Segment.height Segment.slope segmentPoint
      dsimp only
      field_simp [dx.ne']
      <;> ring
  · rintro ⟨inRange,ht⟩
    let u := (p.1-s.left.1)/(s.right.1-s.left.1)
    have h₁ := inRange.1
    have h₂ := inRange.2
    refine ⟨u,div_nonneg (sub_nonneg.mpr h₁) dx.le,
      (div_le_one dx).mpr (sub_le_sub_right h₂ _),?_⟩
    apply Prod.ext
    · change s.left.1+u*(s.right.1-s.left.1) = p.1
      dsimp only [u]
      rw [div_mul_cancel₀ _ dx.ne']
      ring
    · change s.left.2+u*(s.right.2-s.left.2) = p.2
      rw [← ht]
      unfold Segment.height Segment.slope
      dsimp only [u]
      field_simp [dx.ne']

theorem meet_iff_intersects (s t : Segment K) :
    Meet s t ↔ Intersects s.left s.right t.left t.right := by
  constructor
  · rintro ⟨x,hs,ht,e⟩
    exact ⟨(x,s.height x),(onSegment_iff_graph _ _).mpr ⟨hs,rfl⟩,
      (onSegment_iff_graph _ _).mpr ⟨ht,e.symm⟩⟩
  · rintro ⟨p,hp,hq⟩
    obtain ⟨hs,es⟩ := (onSegment_iff_graph _ _).mp hp
    obtain ⟨ht,et⟩ := (onSegment_iff_graph _ _).mp hq
    exact ⟨p.1,hs,ht,es.trans et.symm⟩

theorem meetTest_eq_segmentTest (s t : Segment K) :
    meetTest s t = segmentsIntersect s.left s.right t.left t.right := by
  rw [Bool.eq_iff_iff,meetTest_correct,segmentsIntersect_iff,meet_iff_intersects]

theorem anySlabIntersect_segment_correct (ss : List (Segment K)) (hn : ss.Nodup) :
    anySlabIntersect ss = true ↔
      ∃ s ∈ ss, ∃ t ∈ ss, s ≠ t ∧ Intersects s.left s.right t.left t.right := by
  rw [anySlabIntersect_correct ss hn]
  simp only [HasIntersection,meet_iff_intersects]

end CLRS.ComputationalGeometry.Sweep
