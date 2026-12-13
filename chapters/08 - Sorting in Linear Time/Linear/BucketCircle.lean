import Linear.BucketContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Equal-area buckets on the disk -/
namespace CLRS.Linear.Bucket
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2)

def disk : Measure Point :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (closedBall 0 1)

def radiusSq (x : Point) := ‖x‖^2

private theorem pi_ne : ENNReal.ofReal Real.pi ≠ 0 := by positivity

private theorem pi_finite : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_ne_top

instance : IsProbabilityMeasure disk := by
  constructor
  rw [disk,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.inv_mul_cancel pi_ne pi_finite]

theorem radiusSq_continuous : Continuous radiusSq := continuous_norm.pow 2

theorem radiusSq_preimage {u : ℝ} (hu : 0 ≤ u) :
    radiusSq ⁻¹' Iic u = closedBall 0 (Real.sqrt u) := by
  ext x
  have h := Real.sq_sqrt hu
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have hs := Real.sqrt_nonneg u
  simp only [mem_preimage,mem_Iic,radiusSq,mem_closedBall,dist_zero_right]
  exact ⟨fun h₀ => le_of_not_gt fun h₁ => (not_lt_of_ge h₀)
      (by rw [← h]; exact pow_lt_pow_left₀ h₁ hs (by decide : 2 ≠ 0)),
    fun h₀ => h ▸ pow_le_pow_left₀ hx h₀ 2⟩

/-- Under normalized area measure the radius squared is uniform. -/
theorem disk_image : disk.map radiusSq = uniform01 := by
  letI : IsProbabilityMeasure (disk.map radiusSq) := isProbabilityMeasure_map radiusSq_continuous.measurable.aemeasurable
  apply Measure.ext_of_Iic
  intro u
  rw [uniform_Iic, Measure.map_apply radiusSq_continuous.measurable measurableSet_Iic]
  by_cases hu : 0 ≤ u
  · rw [radiusSq_preimage hu,disk,Measure.smul_apply,Measure.restrict_apply isClosed_closedBall.measurableSet]
    rw [show closedBall (0:Point) (Real.sqrt u) ∩ closedBall 0 1 =
        closedBall 0 (min (Real.sqrt u) 1) by ext x; simp [le_min]]
    rw [EuclideanSpace.volume_closedBall_fin_two]
    have e : ENNReal.ofReal (min (Real.sqrt u) 1)^2 = ENNReal.ofReal (min 1 u) := by
      rw [← ENNReal.ofReal_pow (by positivity)]
      congr 1
      by_cases h : u ≤ 1
      · have h' : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt h
        rw [min_eq_left h', min_eq_right h,Real.sq_sqrt hu]
      · have h₁ := (le_of_not_ge h)
        have h' : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt h₁
        rw [min_eq_right h', min_eq_left h₁,one_pow]
    rw [e]
    change (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal (min 1 u) * ENNReal.ofReal Real.pi) = _
    rw [mul_left_comm, ENNReal.inv_mul_cancel pi_ne pi_finite, mul_one]
  · have e : radiusSq ⁻¹' Iic u = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro x hx
      exact hu ((sq_nonneg ‖x‖).trans hx)
    rw [e,measure_empty, ENNReal.ofReal_eq_zero.mpr ((min_le_right _ _).trans (le_of_not_ge hu))]

theorem disk_bucket {m : ℕ} (hm : 0 < m) (i : Fin m) :
    disk {x | index hm (radiusSq x) = i} = ENNReal.ofReal (1/(m:ℝ)) := by
  change disk (radiusSq ⁻¹' {x | index hm x = i}) = _
  rw [← Measure.map_apply radiusSq_continuous.measurable (measurable_bucket hm i),
    disk_image,uniform_bucket]

theorem disk_sort {m : ℕ} (hm : 0 < m) (xs : List Point) :
    (sort radiusSq (index hm ∘ radiusSq) xs).Perm xs ∧
      (sort radiusSq (index hm ∘ radiusSq) xs).Pairwise (fun a b => ‖a‖ ≤ ‖b‖) := by
  obtain ⟨p,h⟩ := real_sort hm radiusSq id monotone_id xs
  refine ⟨p,h.imp (fun {a b} h => ?_)⟩
  apply le_of_not_gt
  intro e
  exact not_lt_of_ge h (pow_lt_pow_left₀ e (norm_nonneg _) (by decide : 2 ≠ 0))

end
end CLRS.Linear.Bucket
