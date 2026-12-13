import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! The characteristic exponent depends only on the positive weights and
the contraction ratios. No recurrence or cost function is needed to define it. -/

open Filter Topology Real Finset

namespace CLRS.Divide.Akra

/-- A nonempty finite family of positive contracting terms has a unique
real exponent for which the weighted sum is one. -/
theorem exponent {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (h1 : ∀ i, b i < 1) :
    ∃! p : ℝ, ∑ i, a i * (b i)^p = 1 := by
  let F (x : ℝ) := ∑ i, a i * (b i)^x
  have hc : Continuous F :=
    continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_const.rpow continuous_id (fun _ => .inl (hb i).ne'))
  have hd : StrictAnti F := by
    intro x y hxy
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty <| fun i _ =>
      mul_lt_mul_of_pos_left (strictAnti_rpow_of_base_lt_one (hb i) (h1 i) hxy) (ha i)
  have hz : Tendsto F atTop (𝓝 0) := by
    have h (i : ι) : Tendsto (fun x : ℝ => a i * b i ^ x) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_atTop_of_base_lt_one (b i) (by linarith [hb i]) (h1 i)).const_mul (a i)
    simpa [F] using tendsto_finset_sum univ (fun i _ => h i)
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hu : Tendsto F atBot atTop := by
    have hj := (tendsto_rpow_atBot_of_base_lt_one (b j) (hb j) (h1 j)).const_mul_atTop (ha j)
    exact tendsto_atTop_mono (fun x => single_le_sum (f := fun i => a i * b i ^ x)
      (fun i _ => mul_nonneg (ha i).le (rpow_nonneg (hb i).le _)) (mem_univ j)) hj
  obtain ⟨p,hp⟩ := mem_range_of_exists_le_of_exists_ge hc
    (hz.eventually_le_const zero_lt_one).exists (hu.eventually_ge_atTop 1).exists
  exact ⟨p, hp, fun q hq => hd.injective (hq.trans hp.symm)⟩

end CLRS.Divide.Akra
