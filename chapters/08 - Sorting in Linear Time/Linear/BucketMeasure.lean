import Linear.BucketCircle
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Expected bucket work under independent sampling -/
namespace CLRS.Linear.Bucket
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
noncomputable section

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] {m t : ℕ}

def labels (X : Fin t → Ω → α) (idx : α → Fin m) (ω : Ω) : Fin t → Fin m :=
  fun i => idx (X i ω)

def event (X : Fin t → Ω → α) (idx : α → Fin m) (w : Fin t → Fin m) : Set Ω :=
  {ω | labels X idx ω = w}

omit [MeasurableSpace Ω] [MeasurableSpace α] in
theorem event_eq (X : Fin t → Ω → α) (idx : α → Fin m) (w : Fin t → Fin m) :
    event X idx w = ⋂ i ∈ (univ : Finset (Fin t)), X i ⁻¹' {x | idx x = w i} := by
  ext ω
  simp [event,labels,funext_iff]

theorem event_measurable (X : Fin t → Ω → α) (idx : α → Fin m)
    (hx : ∀ i, Measurable (X i)) (hi : ∀ i, MeasurableSet {x | idx x = i})
    (w : Fin t → Fin m) : MeasurableSet (event X idx w) := by
  rw [event_eq]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => (hi _).preimage (hx i)))

omit [IsProbabilityMeasure μ] in
theorem label_mass (X : Fin t → Ω → α) (idx : α → Fin m)
    (H : iIndepFun X μ) (hi : ∀ i, MeasurableSet {x | idx x = i})
    (M : ∀ i j, μ (X i ⁻¹' {x | idx x = j}) = ENNReal.ofReal (1/(m:ℝ)))
    (w : Fin t → Fin m) :
    μ (event X idx w) = ENNReal.ofReal ((m:ℝ)⁻¹ ^ t) := by
  rw [event_eq, H.measure_inter_preimage_eq_mul univ (fun _ _ => hi _)]
  simp only [M,Finset.prod_const,card_univ,Fintype.card_fin,one_div]
  rw [← ENNReal.ofReal_pow (by positivity)]

theorem label_integral (X : Fin t → Ω → α) (idx : α → Fin m)
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ)
    (hi : ∀ i, MeasurableSet {x | idx x = i})
    (M : ∀ i j, μ (X i ⁻¹' {x | idx x = j}) = ENNReal.ofReal (1/(m:ℝ)))
    (g : List (Fin m) → ℝ) :
    (∫ ω, g (List.ofFn (labels X idx ω)) ∂μ) = mean t g := by
  classical
  have E (w : Fin t → Fin m) := event_measurable X idx HX hi w
  have q (ω : Ω) : g (List.ofFn (labels X idx ω)) =
      ∑ w : Fin t → Fin m, (event X idx w).indicator (fun _ => g (List.ofFn w)) ω := by
    simp [event, Set.indicator_apply]
  simp_rw [q]
  rw [integral_finset_sum]
  · have eq (w : Fin t → Fin m) :
        (∫ ω, (event X idx w).indicator (fun _ => g (List.ofFn w)) ω ∂μ) =
          ((m:ℝ)⁻¹ ^ t) * g (List.ofFn w) := by
      rw [integral_indicator (E w), integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,label_mass X idx H hi M w,ENNReal.toReal_ofReal (by positivity)]
      rfl
    simp_rw [eq]
    rw [← mul_sum]
    rfl
  · intro w _
    exact (integrable_const _).indicator (E w)

theorem expected_uniform {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = uniform01) :
    (∫ ω, budget (List.ofFn (labels X (index hm) ω)) ∂μ) = 3*m-1 := by
  rw [label_integral X (index hm) HX H (measurable_bucket hm) _ budget,expected_budget hm]
  intro i j
  rw [← Measure.map_apply (HX i) (measurable_bucket hm j),law,uniform_bucket]

theorem expected_cdf {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = ν) (cont : Continuous (cdf ν : ℝ → ℝ)) :
    (∫ ω, budget (List.ofFn (labels X (index hm ∘ cdf ν) ω)) ∂μ) = 3*m-1 := by
  have h (j : Fin m) : MeasurableSet {x | index hm (cdf ν x) = j} :=
    (measurable_bucket hm j).preimage cont.measurable
  rw [label_integral X (index hm ∘ cdf ν) HX H h _ budget, expected_budget hm]
  intro i j
  change μ (X i ⁻¹' {x | index hm (cdf ν x) = j}) = _
  rw [← Measure.map_apply (HX i) (h j),law,cdf_bucket cont]

theorem expected_disk {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → Point)
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = disk) :
    (∫ ω, budget (List.ofFn (labels X (index hm ∘ radiusSq) ω)) ∂μ) = 3*m-1 := by
  have h (j : Fin m) : MeasurableSet {x | index hm (radiusSq x) = j} :=
    (measurable_bucket hm j).preimage radiusSq_continuous.measurable
  rw [label_integral X (index hm ∘ radiusSq) HX H h _ budget, expected_budget hm]
  intro i j
  change μ (X i ⁻¹' {x | index hm (radiusSq x) = j}) = _
  rw [← Measure.map_apply (HX i) (h j),law,disk_bucket]

end
end CLRS.Linear.Bucket
