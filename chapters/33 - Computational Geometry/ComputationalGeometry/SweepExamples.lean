import ComputationalGeometry.SweepEvents
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace CLRS.ComputationalGeometry.Sweep

private def a : Segment ℚ := ⟨(3,4),(6,4),by norm_num⟩
private def b : Segment ℚ := ⟨(0,0),(7,2),by norm_num⟩
private def c : Segment ℚ := ⟨(1,6),(4,0),by norm_num⟩
private def d : Segment ℚ := ⟨(2,0),(5,4),by norm_num⟩

/-- Execute the proposed non-stopping report variant on four segments. -/
def reportFixture : List (Point ℚ × Point ℚ) :=
  (reportEvents (eventSchedule [a,b,c,d]) []).map fun pair => (pair.1.left,pair.2.left)

/-- info: [((0, 0), 1, 6), ((2, 0), 0, 0)] -/
#guard_msgs in
#eval reportFixture

theorem unreported_pair_meets : Intersects a.left a.right d.left d.right := by
  refine (meet_iff_intersects _ _).mp ⟨5,?_⟩
  norm_num [Segment.Supports,Segment.height,Segment.slope,a,d]

/-- The first report meets at x=7/2, whereas b and d already meet at x=28/11. -/
theorem reportEvents_not_left_to_right :
    (∀ x, b.height x = c.height x → x = (7/2 : ℚ)) ∧
    b.Supports (28/11) ∧ d.Supports (28/11) ∧
    b.height (28/11) = d.height (28/11) ∧ (28/11 : ℚ) < 7/2 := by
  constructor
  · intro x hx
    norm_num [b,c,Segment.height,Segment.slope] at hx
    linarith
  · norm_num [b,d,Segment.Supports,Segment.height,Segment.slope]

def gridCross {n : ℕ} (p : Fin n × Fin n) : Point ℚ :=
  (p.1.val,p.2.val)

theorem gridCross_injective (n : ℕ) : Function.Injective (gridCross (n := n)) := by
  intro a b e
  apply Prod.ext
  · apply Fin.ext
    have h : (a.1.val : ℚ) = (b.1.val : ℚ) := congrArg Prod.fst e
    exact_mod_cast h
  · apply Fin.ext
    have h : (a.2.val : ℚ) = (b.2.val : ℚ) := congrArg Prod.snd e
    exact_mod_cast h

/-- Exercise 33.2-1: n vertical and n horizontal segments realize n² distinct crossings. -/
theorem grid_crossings_card (n : ℕ) :
    (Finset.univ.image (gridCross (n := n))).card = n*n := by
  rw [Finset.card_image_of_injective _ (gridCross_injective n)]
  simp

theorem grid_crossings_membership {n : ℕ} (i j : Fin n) :
    OnSegment (0,(j.val : ℚ)) (n,(j.val : ℚ)) (gridCross (i,j)) ∧
      OnSegment ((i.val : ℚ),0) ((i.val : ℚ),n) (gridCross (i,j)) := by
  have npos : (0 : ℚ) < n := by exact_mod_cast (i.isLt.pos)
  have ih : (i.val : ℚ) ≤ n := by exact_mod_cast i.isLt.le
  have jh : (j.val : ℚ) ≤ n := by exact_mod_cast j.isLt.le
  constructor
  · refine ⟨(i.val : ℚ)/n,div_nonneg (by positivity) npos.le,(div_le_one npos).mpr ih,?_⟩
    apply Prod.ext <;> simp [segmentPoint,gridCross] <;> exact div_mul_cancel₀ _ npos.ne'
  · refine ⟨(j.val : ℚ)/n,div_nonneg (by positivity) npos.le,(div_le_one npos).mpr jh,?_⟩
    apply Prod.ext <;> simp [segmentPoint,gridCross] <;> exact div_mul_cancel₀ _ npos.ne'

end CLRS.ComputationalGeometry.Sweep
