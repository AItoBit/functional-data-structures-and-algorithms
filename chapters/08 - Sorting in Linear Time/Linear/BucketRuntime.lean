import Linear.BucketExamples

/-! # Expected comparison work of the bucket algorithms -/
namespace CLRS.Linear.Bucket
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
noncomputable section

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] {m : ℕ}

theorem budget_integrable (X : Fin m → Ω → α) (idx : α → Fin m)
    (HX : ∀ i, Measurable (X i)) (hi : ∀ i, MeasurableSet {x | idx x = i}) :
    Integrable (fun ω => budget (List.ofFn (labels X idx ω))) μ := by
  classical
  have E (w : Fin m → Fin m) := event_measurable X idx HX hi w
  have q (ω : Ω) : budget (List.ofFn (labels X idx ω)) =
      ∑ w : Fin m → Fin m, (event X idx w).indicator (fun _ => budget (List.ofFn w)) ω := by
    simp [event,Set.indicator_apply]
  simp_rw [q]
  exact integrable_finset_sum _ (fun i _ => (integrable_const _).indicator (E i))

/-- The nonnegative expected charge lies between n and 3n−1. The
formulation via the lower Lebesgue integral also gives a bound for an
arbitrary admissible cost function, without a separate measurability premise. -/
theorem expected_work (X : Fin m → Ω → α) (idx : α → Fin m)
    (HX : ∀ i, Measurable (X i)) (hi : ∀ i, MeasurableSet {x | idx x = i})
    (mean_budget : (∫ ω, budget (List.ofFn (labels X idx ω)) ∂μ) = 3*m-1)
    (work : List α → ℕ) (lo : ∀ xs, xs.length ≤ work xs)
    (up : ∀ xs, (work xs:ℝ) ≤ budget (xs.map idx)) :
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (work (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (work (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) := by
  constructor
  · have h := lintegral_mono (μ:=μ) (g:=fun ω => (work (List.ofFn (fun i => X i ω)):ℝ≥0∞))
      (f:=fun _ => (m:ℝ≥0∞)) (fun ω => by
        change (m:ℝ≥0∞) ≤ (work (List.ofFn (fun i => X i ω)):ℝ≥0∞)
        exact_mod_cast (show m ≤ work (List.ofFn (fun i => X i ω)) by
          simpa using lo (List.ofFn (fun i => X i ω))))
    simpa using h
  · have B := ofReal_integral_eq_lintegral_ofReal (budget_integrable (μ:=μ) X idx HX hi)
      (Filter.Eventually.of_forall (fun ω => show 0 ≤ budget (List.ofFn (labels X idx ω)) by unfold budget; positivity))
    rw [mean_budget] at B
    rw [B]
    apply lintegral_mono
    intro ω
    change (work (List.ofFn (fun i => X i ω)):ℝ≥0∞) ≤
      ENNReal.ofReal (budget (List.ofFn (labels X idx ω)))
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    simpa only [List.map_ofFn,labels] using up (List.ofFn (fun i => X i ω))

theorem ins_expected {β : Type*} [LinearOrder β] {m : ℕ}
    (X : Fin m → Ω → α) (key : α → β) (idx : α → Fin m)
    (HX : ∀ i, Measurable (X i)) (hi : ∀ i, MeasurableSet {x | idx x = i})
    (mb : (∫ ω, budget (List.ofFn (labels X idx ω)) ∂μ) = 3*m-1) :
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (insWork key idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (insWork key idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) :=
  expected_work X idx HX hi mb _ (charged_lo key idx) (charged_budget key idx)

theorem merge_expected {β : Type*} [LinearOrder β] {m : ℕ}
    (X : Fin m → Ω → α) (key : α → β) (idx : α → Fin m)
    (HX : ∀ i, Measurable (X i)) (hi : ∀ i, MeasurableSet {x | idx x = i})
    (mb : (∫ ω, budget (List.ofFn (labels X idx ω)) ∂μ) = 3*m-1) :
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (mergeWork key idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (mergeWork key idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) :=
  expected_work X idx HX hi mb _ (fun _ => Nat.le_add_right _ _) (merge_budget key idx)

theorem uniform_insertion_time {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ) (law : ∀ i, μ.map (X i) = uniform01) :
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (insWork id (index hm) (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (insWork id (index hm) (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) :=
  ins_expected X id _ HX (measurable_bucket hm) (expected_uniform hm X HX H law)

theorem uniform_merge_time {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ) (law : ∀ i, μ.map (X i) = uniform01) :
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (mergeWork id (index hm) (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (mergeWork id (index hm) (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) :=
  merge_expected X id _ HX (measurable_bucket hm) (expected_uniform hm X HX H law)

theorem cdf_time {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (cont : Continuous (cdf ν : ℝ → ℝ))
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ) (law : ∀ i, μ.map (X i) = ν) :
    let idx := index hm ∘ cdf ν
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (insWork id idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (insWork id idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) :=
  ins_expected X id _ HX (fun j => (measurable_bucket hm j).preimage cont.measurable)
    (expected_cdf hm X HX H law cont)

theorem disk_time {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → Point)
    (HX : ∀ i, Measurable (X i)) (H : iIndepFun X μ) (law : ∀ i, μ.map (X i) = disk) :
    let idx := index hm ∘ radiusSq
    (m:ℝ≥0∞) ≤ (∫⁻ ω, (insWork radiusSq idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ∧
      (∫⁻ ω, (insWork radiusSq idx (List.ofFn (fun i => X i ω)):ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (3*m-1) :=
  ins_expected X radiusSq _ HX (fun j => (measurable_bucket hm j).preimage radiusSq_continuous.measurable)
    (expected_disk hm X HX H law)

end
end CLRS.Linear.Bucket
