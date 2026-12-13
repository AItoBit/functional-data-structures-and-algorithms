import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Linear.BucketLaw
import Mathlib.Probability.CDF

/-! # Continuous distributions and uniform bucket indices -/
namespace CLRS.Linear.Bucket
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A clamp at the last bucket allows the endpoint one as well. -/
def index {m : ℕ} (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨min (m-1) ⌊(m:ℝ)*x⌋₊, (min_le_left _ _).trans_lt (by omega)⟩

theorem index_mono {m : ℕ} (hm : 0 < m) : Monotone (index hm) := by
  intro x y h
  exact min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

theorem real_sort {α : Type*} {m : ℕ} (hm : 0 < m) (key : α → ℝ) (F : ℝ → ℝ)
    (hF : Monotone F) (xs : List α) :
    (sort key (index hm ∘ F ∘ key) xs).Perm xs ∧
      (sort key (index hm ∘ F ∘ key) xs).Pairwise (fun a b => key a ≤ key b) := by
  apply sort_spec
  intro a _ b _ h
  exact le_of_not_gt fun e => not_lt_of_ge ((index_mono hm) (hF e.le)) h

/-- The sublevel set at an interior probability is closed and has a largest
point. This remains true for a CDF with flat regions. -/
theorem cdf_cut {μ : Measure ℝ} (h : Continuous (cdf μ : ℝ → ℝ))
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ b : ℝ, (cdf μ : ℝ → ℝ) ⁻¹' Iic u = Iic b ∧ cdf μ b = u := by
  let S := (cdf μ : ℝ → ℝ) ⁻¹' Iic u
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu)).exists
  obtain ⟨c,hc⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu')).exists
  have H : S.Nonempty := ⟨a,ha.le⟩
  have B : BddAbove S := ⟨c,fun x hx => le_of_not_gt fun hcx =>
    (not_lt_of_ge (show cdf μ x ≤ u from hx)) (hc.trans_le (monotone_cdf μ hcx.le))⟩
  have SC : IsClosed S := isClosed_Iic.preimage h
  let b := sSup S
  have sb : b ∈ S := SC.csSup_mem H B
  have e : S = Iic b := by
    ext x; exact ⟨le_csSup B, fun hx => (monotone_cdf μ hx).trans sb⟩
  have eq : cdf μ b = u := by
    refine le_antisymm sb (le_of_not_gt fun hb => ?_)
    have ne := h.continuousAt.eventually (gt_mem_nhds hb)
    have e₁ : ∀ᶠ x in 𝓝[>] b, b < x := self_mem_nhdsWithin
    have e₂ : ∀ᶠ x in 𝓝[>] b, cdf μ x < u := (nhdsWithin_le_nhds : 𝓝[>] b ≤ 𝓝 b) ne
    obtain ⟨x,hx,hx'⟩ := (e₁.and e₂).exists
    have Hx : x ∈ S := hx'.le
    rw [e] at Hx
    exact not_lt_of_ge Hx hx
  exact ⟨b,e,eq⟩

def uniform01 : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure uniform01 := by
  constructor
  norm_num [uniform01, Measure.restrict_apply, Real.volume_Icc]

theorem uniform_Iic (u : ℝ) :
    uniform01 (Iic u) = ENNReal.ofReal (min 1 u) := by
  rw [uniform01,Measure.restrict_apply measurableSet_Iic]
  rw [show Iic u ∩ Icc (0:ℝ) 1 = Icc 0 (min 1 u) by ext x; simp [le_min]; tauto]
  rw [Real.volume_Icc,sub_zero]

theorem cdf_image_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Continuous (cdf μ : ℝ → ℝ)) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (μ.map (cdf μ)) (Iic u) = ENNReal.ofReal u := by
  obtain ⟨b,e,hb⟩ := cdf_cut h hu hu'
  rw [Measure.map_apply h.measurable measurableSet_Iic,e,← ofReal_cdf,hb]

/-- Probability integral transform, including distributions with a CDF
that is continuous but not strictly increasing. -/
theorem cdf_image {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Continuous (cdf μ : ℝ → ℝ)) :
    μ.map (cdf μ) = uniform01 := by
  have L : IsProbabilityMeasure (μ.map (cdf μ)) := isProbabilityMeasure_map h.measurable.aemeasurable
  apply Measure.ext_of_Iic
  intro u
  rw [uniform_Iic]
  by_cases hu : 0 < u
  · by_cases hu' : u < 1
    · rw [min_eq_right hu'.le,cdf_image_Iic h hu hu']
    · rw [min_eq_left (le_of_not_gt hu'),ENNReal.ofReal_one,
        Measure.map_apply h.measurable measurableSet_Iic]
      have e : (cdf μ : ℝ → ℝ) ⁻¹' Iic u = univ :=
        eq_univ_of_forall (fun x => (cdf_le_one μ x).trans (le_of_not_gt hu'))
      rw [e,measure_univ]
  · have U : ENNReal.ofReal (min 1 u) = 0 :=
      ENNReal.ofReal_eq_zero.mpr ((min_le_right _ _).trans (le_of_not_gt hu))
    rw [U]
    apply le_antisymm _ (zero_le _)
    by_contra! hne
    let a := ((μ.map (cdf μ)) (Iic u)).toReal
    have na : 0 < a := ENNReal.toReal_pos hne.ne' (measure_ne_top _ _)
    let v := min (a/2) (1/2)
    have vp : 0 < v := lt_min (by positivity) (by norm_num)
    have vl : v < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have sub : Iic u ⊆ Iic v := Iic_subset_Iic.mpr ((le_of_not_gt hu).trans vp.le)
    have m := measure_mono (μ:=μ.map (cdf μ)) sub
    rw [cdf_image_Iic h vp vl] at m
    have ma : a ≤ v := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) vp.le).mp m
    linarith [ma.trans (min_le_left (a/2) (1/2))]


theorem index_lt {m j : ℕ} (hj : 0 < j) (hjm : j < m) (x : ℝ) :
    (index (hj.trans hjm) x).val < j ↔ x < (j:ℝ)/m := by
  have hm : (0:ℝ) < m := by exact_mod_cast hj.trans hjm
  have e : min (m-1) ⌊(m:ℝ)*x⌋₊ < j ↔ ⌊(m:ℝ)*x⌋₊ < j := by omega
  change min (m-1) ⌊(m:ℝ)*x⌋₊ < j ↔ _
  rw [e]
  by_cases hx : 0 ≤ x
  · rw [Nat.floor_lt (mul_nonneg hm.le hx),lt_div_iff₀ hm,mul_comm]
  · have g : (m:ℝ)*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_ge hx)
    rw [Nat.floor_of_nonpos g]
    exact ⟨fun _ => (lt_of_not_ge hx).trans (by positivity),fun _ => hj⟩

def binPrefix {m : ℕ} (hm : 0 < m) (j : ℕ) : Set ℝ :=
  {x | (index hm x).val < j}

theorem measurable_prefix {m : ℕ} (hm : 0 < m) (j : ℕ) :
    MeasurableSet (binPrefix hm j) := by
  by_cases j0 : j = 0
  · subst j; simp [binPrefix]
  by_cases hj : j < m
  · rw [show binPrefix hm j = Iio ((j:ℝ)/m) by ext x; exact index_lt (by omega) hj x]
    exact measurableSet_Iio
  · rw [show binPrefix hm j = univ by
      exact eq_univ_of_forall (fun x => (index hm x).isLt.trans_le (le_of_not_gt hj))]
    exact MeasurableSet.univ

theorem uniform_prefix {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    uniform01 (binPrefix hm j) = ENNReal.ofReal ((j:ℝ)/m) := by
  by_cases j0 : j = 0
  · subst j; simp [binPrefix]
  by_cases h : j < m
  · have h₀ : (0:ℝ) ≤ (j:ℝ)/m := by positivity
    have h₁ : (j:ℝ)/m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast h)
    rw [show binPrefix hm j = Iio ((j:ℝ)/m) by ext x; exact index_lt (by omega) h x,
      uniform01, Measure.restrict_apply measurableSet_Iio]
    rw [show Iio ((j:ℝ)/m) ∩ Icc (0:ℝ) 1 = Ico 0 ((j:ℝ)/m) by
      ext x; simp; constructor
      · exact fun ⟨a,b,c⟩ => ⟨b,a⟩
      · exact fun ⟨a,b⟩ => ⟨b,a,b.le.trans h₁.le⟩]
    rw [Real.volume_Ico,sub_zero]
  · have e : j = m := by omega
    subst j
    rw [show binPrefix hm m = univ by exact eq_univ_of_forall (fun x => (index hm x).isLt),
      measure_univ, div_self (by positivity),ENNReal.ofReal_one]

theorem bucket_preimage {m : ℕ} (hm : 0 < m) (i : Fin m) :
    {x | index hm x = i} = binPrefix hm (i.val+1) \ binPrefix hm i.val := by
  ext x
  change index hm x = i ↔ (index hm x).val < i.val+1 ∧ ¬ (index hm x).val < i.val
  rw [Fin.ext_iff]
  omega

theorem measurable_bucket {m : ℕ} (hm : 0 < m) (i : Fin m) :
    MeasurableSet {x | index hm x = i} := by
  rw [bucket_preimage]
  exact (measurable_prefix hm _).diff (measurable_prefix hm _)

theorem uniform_bucket {m : ℕ} (hm : 0 < m) (i : Fin m) :
    uniform01 {x | index hm x = i} = ENNReal.ofReal (1/(m:ℝ)) := by
  have sub : binPrefix hm i.val ⊆ binPrefix hm (i.val+1) := fun _ hx => Nat.lt_succ_of_lt hx
  rw [bucket_preimage, measure_diff (μ:=uniform01) sub
    (measurable_prefix hm _).nullMeasurableSet (measure_ne_top _ _),
    uniform_prefix hm i.isLt, uniform_prefix hm i.isLt.le, ← ENNReal.ofReal_sub _ (show (0:ℝ) ≤ (i.val:ℝ)/m by positivity)]
  congr 1
  push_cast
  ring

theorem cdf_bucket {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Continuous (cdf μ : ℝ → ℝ)) {m : ℕ} (hm : 0 < m) (i : Fin m) :
    μ {x | index hm (cdf μ x) = i} = ENNReal.ofReal (1/(m:ℝ)) := by
  change μ ((cdf μ : ℝ → ℝ) ⁻¹' {x | index hm x = i}) = _
  rw [← Measure.map_apply h.measurable (measurable_bucket hm i),cdf_image h,uniform_bucket]

end
end CLRS.Linear.Bucket
