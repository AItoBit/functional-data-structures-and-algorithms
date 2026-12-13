import Prob.HiringCost
import Prob.Shuffle

/-! # The combined randomized hiring procedure

Use the concrete in-place shuffle before interviewing. The results
average over the actual trace space of suffix choices. -/

namespace CLRS.Prob.Shuffle
open Finset
variable {n : ℕ}

def randomHire (A : Order n) (t : Trace n) : ℕ :=
  Hiring.randomized A (fisher n t)

theorem randomHire_law (A : Order n) (f : ℕ → ℝ) :
    (∑ t : Trace n, f (randomHire A t)) / Fintype.card (Trace n) =
      Hiring.average (fun σ : Order n => f (Hiring.hires σ)) := by
  rw [← Hiring.input_independent A f,tracenum]
  unfold Hiring.average
  congr 1
  exact (fisherEquiv n).sum_comp (fun σ => f (Hiring.randomized A σ))

theorem randomHire_cost (A : Order n) (ch : ℝ) :
    (∑ t : Trace n, ch * randomHire A t) / Fintype.card (Trace n) = ch * Hiring.H n :=
  (randomHire_law A (fun h => ch * h)).trans (Hiring.averageCost_eq ch n)

end CLRS.Prob.Shuffle
