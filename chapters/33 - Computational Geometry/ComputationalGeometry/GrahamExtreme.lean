import ComputationalGeometry.GrahamCost
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.LinearCombination

namespace CLRS.ComputationalGeometry.Graham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem distance_nonneg (u v : Point K) : 0 ≤ distanceSq u v := by
  unfold distanceSq
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem distance_positive {u v : Point K} (ne : u ≠ v) : 0 < distanceSq u v := by
  unfold distanceSq
  by_cases ex : u.1 = v.1
  · have ey : u.2 ≠ v.2 := fun q => ne (Prod.ext ex q)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr ey))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ex)) (sq_nonneg _)

theorem distance_convex_identity (u v y : Point K) (a b : K) (sum : a+b=1) :
    distanceSq (a • u+b • v) y =
      a*distanceSq u y+b*distanceSq v y-a*b*distanceSq u v := by
  obtain rfl : b = 1-a := by linarith
  change ((a*u.1+(1-a)*v.1)-y.1)^2+((a*u.2+(1-a)*v.2)-y.2)^2 = _
  unfold distanceSq
  ring

theorem convex_distance_ball (y : Point K) (d : K) :
    Convex K {z | distanceSq z y ≤ d} := by
  intro u hu v hv a b ha hb sum
  change distanceSq u y ≤ d at hu
  change distanceSq v y ≤ d at hv
  change distanceSq (a • u+b • v) y ≤ d
  rw [distance_convex_identity u v y a b sum]
  have first := mul_le_mul_of_nonneg_left hu ha
  have second := mul_le_mul_of_nonneg_left hv hb
  have nonneg := mul_nonneg (mul_nonneg ha hb) (distance_nonneg u v)
  have e : a*d+b*d=d := by rw [← add_mul,sum,one_mul]
  linarith

theorem extreme_farthest (points : List (Point K)) {x y : Point K} (hx : x ∈ points)
    (bound : ∀ z ∈ points, distanceSq z y ≤ distanceSq x y) :
    x ∈ (hull points).extremePoints K := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hull_mem_of_mem hx,fun u hu v hv inter => ?_⟩
  have contains : hull points ⊆ {z | distanceSq z y ≤ distanceSq x y} :=
    hull_min (convex_distance_ball y (distanceSq x y)) bound
  obtain ⟨a,b,ha,hb,sum,eq⟩ := inter
  by_cases same : u = v
  · subst v
    rw [← add_smul,sum,one_smul] at eq
    exact eq
  · exfalso
    have hu' : distanceSq u y ≤ distanceSq x y := contains hu
    have hv' : distanceSq v y ≤ distanceSq x y := contains hv
    have first := mul_le_mul_of_nonneg_left hu' ha.le
    have second := mul_le_mul_of_nonneg_left hv' hb.le
    have positive := mul_pos (mul_pos ha hb) (distance_positive same)
    have val := distance_convex_identity u v y a b sum
    rw [eq] at val
    have e : a*distanceSq x y+b*distanceSq x y=distanceSq x y := by
      rw [← add_mul,sum,one_mul]
    linarith

/-- Exercise 33.3-3. Both endpoints of every maximizing input pair are hull vertices. -/
theorem farthest_pair_vertices (points : List (Point K)) {x y : Point K} (hx : x ∈ points)
    (hy : y ∈ points)
    (bound : ∀ a ∈ points, ∀ b ∈ points, distanceSq a b ≤ distanceSq x y) :
    x ∈ (hull points).extremePoints K ∧ y ∈ (hull points).extremePoints K := by
  refine ⟨extreme_farthest points hx (fun z hz => bound z hz y hy),?_⟩
  apply extreme_farthest points hy
  intro z hz
  rw [distanceSq_swap z x,distanceSq_swap y x]
  exact bound x hx z hz

/-- The scan cannot discard a genuine extreme point. -/
theorem run_contains_vertices (points : List (Point K)) {x : Point K}
    (extreme : x ∈ (hull points).extremePoints K) : x ∈ run points := by
  rw [← run_hull points] at extreme
  change x ∈ pointSet (run points)
  exact extremePoints_convexHull_subset extreme

/-- Exercise 33.3-2. The parabola embedding preserves the orientation signs
that encode the sorted order along its lower convex chain. -/
def parabola (x : K) : Point K := (x,x^2)

theorem parabola_turn (a b c : K) :
    orient (parabola a) (parabola b) (parabola c) = (b-a)*(c-a)*(c-b) := by
  unfold parabola orient
  dsimp
  ring

theorem parabola_turn_strict {a b c : K} (ab : a < b) (bc : b < c) :
    0 < orient (parabola a) (parabola b) (parabola c) := by
  rw [parabola_turn]
  exact mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))) (sub_pos.mpr bc)

end CLRS.ComputationalGeometry.Graham
