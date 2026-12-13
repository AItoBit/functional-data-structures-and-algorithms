import HashTables.ChainSampling
import Mathlib.Analysis.SpecificLimits.Basic

namespace CLRS.HashTables.Chaining

/-- The probability of rejecting all t independent trials tends to zero
whenever at least one of the equally likely proposals is accepted. -/
theorem rejection_vanishes {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    Filter.Tendsto (fun t : ℕ => (1 - p)^t) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h1) (by linarith)

/-- The tail-sum expected number of proposals for unbounded retries. -/
theorem attempts_exact {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    ∑' t : ℕ, (1-p)^t = p⁻¹ := by
  convert tsum_geometric_of_lt_one (sub_nonneg.mpr h1) (show 1 - p < 1 by linarith) using 1
  ring

/-- Each location has one proposal among mL. Summing the probability it is
first accepted on each possible trial gives 1/n for each of the n locations. -/
theorem location_exact {m L n : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hn : 0 < n) (hle : n ≤ m * L) :
    ∑' t : ℕ, (1-(n : ℝ)/(m*L))^t / (m*L) = (n : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle' : (n : ℝ) ≤ m*L := by exact_mod_cast hle
  have pos := mul_pos hm' hL'
  have p := div_pos hn' pos
  have p1 := (div_le_one pos).mpr hle'
  simp only [div_eq_mul_inv]
  rw [tsum_mul_right]
  have h := attempts_exact p p1
  rw [div_eq_mul_inv] at h
  rw [h]
  field_simp [hm'.ne', hL'.ne', hn'.ne']
  ring

theorem unbounded_work {m L n : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hn : 0 < n) (hle : n ≤ m*L) :
    (∑' t : ℕ, (1-(n : ℝ)/(m*L))^t) + L = L * (1 + (m : ℝ)/n) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle' : (n : ℝ) ≤ m*L := by exact_mod_cast hle
  have pos := mul_pos hm' hL'
  rw [attempts_exact (div_pos hn' pos) ((div_le_one pos).mpr hle')]
  rw [inv_div]
  ring

end CLRS.HashTables.Chaining
