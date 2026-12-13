import Quick.Hybrid
import Quick.CoreMean

namespace CLRS.Quick.Hybrid

/-- An upper bound for the mean partition phase plus the finishing
charge. The finishing bound is uniform over the chosen pivot sequence
and also applies if that phase is averaged across pivot outcomes. -/
theorem actual_budget {α : Type*} [LinearOrder α] {p r k : ℕ}
    (A : Core.Arr α) (hp : 0 < p) (hk : 2 ≤ k) (hle : k ≤ r+1-p)
    (distinct : Core.DistinctOn p r A) {finish : ℝ}
    (hfinish : finish ≤ (r+1-p : ℕ) + (k:ℝ)*(↑(r+1-p : ℕ):ℝ)) :
    Core.meanActual k p r A + finish ≤
      3 * ((↑(r+1-p : ℕ):ℝ)*k +
        (↑(r+1-p : ℕ):ℝ)*Real.log ((↑(r+1-p : ℕ):ℝ)/k)) := by
  rw [Core.meanActual_eq k p r A hk hp distinct]
  exact combined_bound hk hle finish hfinish

end CLRS.Quick.Hybrid
