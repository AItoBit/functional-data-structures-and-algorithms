import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

namespace CLRS.ComputationalGeometry

abbrev Point (K : Type) := K × K

/-- Positive means a counterclockwise turn in the usual oriented plane. -/
def orient {K : Type} [Ring K] (a b c : Point K) : K :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem orient_cyclic {K : Type} [CommRing K] (a b c : Point K) :
    orient a b c = orient b c a := by unfold orient; ring

theorem orient_swap {K : Type} [CommRing K] (a b c : Point K) :
    orient a c b = -orient a b c := by unfold orient; ring

@[simp] theorem orient_self_left {K : Type} [Ring K] (a b : Point K) :
    orient a a b = 0 := by simp [orient]

@[simp] theorem orient_self_right {K : Type} [Ring K] (a b : Point K) :
    orient a b a = 0 := by simp [orient]

@[simp] theorem orient_self_end {K : Type} [CommRing K] (a b : Point K) :
    orient a b b = 0 := by simp [orient,mul_comm]

def distanceSq {K : Type} [Ring K] (a b : Point K) : K :=
  (a.1-b.1)^2+(a.2-b.2)^2

theorem distanceSq_swap {K : Type} [CommRing K] (a b : Point K) :
    distanceSq a b = distanceSq b a := by unfold distanceSq; ring

end CLRS.ComputationalGeometry
