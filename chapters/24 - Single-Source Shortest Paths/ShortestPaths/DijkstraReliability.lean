import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.ShortestPaths.Dijkstra.Reliability

/-- Under independence the probability of a usable path is its product. -/
def probability (path : List ℝ) : ℝ := path.prod
noncomputable def cost (path : List ℝ) : ℝ := (path.map fun a => -Real.log a).sum

theorem positive_product (path : List ℝ) (positive : ∀ a ∈ path, 0 < a) :
    0 < probability path := by
  induction path with
  | nil => simp [probability]
  | cons a rest ih =>
    exact mul_pos (positive a List.mem_cons_self)
      (ih fun b hb => positive b (List.mem_cons_of_mem _ hb))

theorem log_cost (path : List ℝ) (positive : ∀ a ∈ path, 0 < a) :
    cost path = -Real.log (probability path) := by
  induction path with
  | nil => simp [cost,probability]
  | cons a rest ih =>
    have h := fun b hb => positive b (List.mem_cons_of_mem _ hb)
    simp only [cost,probability,List.map_cons,List.sum_cons,List.prod_cons] at *
    have hp : 0 < rest.prod := positive_product rest h
    rw [ih h,Real.log_mul (ne_of_gt (positive a List.mem_cons_self)) (ne_of_gt hp),neg_add]

theorem edge_cost_nonnegative {r : ℝ} (pos : 0 < r) (upper : r ≤ 1) :
    0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos pos.le upper)

/-- The positive-reliability subgraph can use Dijkstra after replacing
each reliability r by the nonnegative weight −log r. -/
theorem order_reverses (path alternate : List ℝ)
    (hp : ∀ r ∈ path, 0 < r) (ha : ∀ r ∈ alternate, 0 < r) :
    probability alternate ≤ probability path ↔ cost path ≤ cost alternate := by
  rw [log_cost path hp,log_cost alternate ha,neg_le_neg_iff,
    Real.log_le_log_iff (positive_product alternate ha) (positive_product path hp)]

theorem zero_path (path : List ℝ) (zero : 0 ∈ path) : probability path = 0 := by
  induction path with
  | nil => simp at zero
  | cons a rest ih =>
    rcases List.mem_cons.mp zero with h | h
    · simp [probability, h.symm]
    · have hp := ih h
      rw [probability,List.prod_cons]
      rw [probability] at hp
      rw [hp,mul_zero]

end CLRS.ShortestPaths.Dijkstra.Reliability
