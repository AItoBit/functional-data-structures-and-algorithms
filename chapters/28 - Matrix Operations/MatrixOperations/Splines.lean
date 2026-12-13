import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Tactic.LinearCombination
namespace CLRS.MatrixOperations.Splines

structure Cubic (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type} [Field K]

def Cubic.eval (p : Cubic K) (x : K) := p.a + p.b*x + p.c*x^2 + p.d*x^3
def Cubic.first (p : Cubic K) (x : K) := p.b + 2*p.c*x + 3*p.d*x^2
def Cubic.second (p : Cubic K) (x : K) := 2*p.c + 6*p.d*x

/-- Hermite segment in normalized coordinates. Physical derivatives are scaled by h. -/
def segment (h y z u v : K) : Cubic K :=
  ⟨y,h*u,3*(z-y)-h*(2*u+v),2*(y-z)+h*(u+v)⟩

theorem endpoints (h y z u v : K) :
    (segment h y z u v).eval 0 = y ∧
    (segment h y z u v).eval 1 = z ∧
    (segment h y z u v).first 0 = h*u ∧
    (segment h y z u v).first 1 = h*v := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [segment,Cubic.eval,Cubic.first] <;> ring

def interior (h k x y z u v w : K) : Prop :=
  k*u + 2*(h+k)*v + h*w = 3*(k*(y-x)/h + h*(z-y)/k)

theorem smooth_join {h k : K} (hh : h ≠ 0) (hk : k ≠ 0)
    (x y z u v w : K) (h2 : (2 : K) ≠ 0) :
    (segment h x y u v).second 1 / h^2 = (segment k y z v w).second 0 / k^2 ↔
      interior h k x y z u v w := by
  unfold segment Cubic.second interior
  constructor <;> intro eq
  · field_simp [hh,hk] at eq ⊢
    apply mul_left_cancel₀ h2
    linear_combination eq
  · field_simp [hh,hk] at eq ⊢
    linear_combination 2*eq

theorem natural_left {h : K} (hh : h ≠ 0) (x y u v : K) (h2 : (2 : K) ≠ 0) :
    (segment h x y u v).second 0 = 0 ↔ 2*u+v = 3*(y-x)/h := by
  unfold segment Cubic.second
  constructor <;> intro he
  · field_simp [hh]
    apply mul_left_cancel₀ h2
    linear_combination -he
  · field_simp [hh] at he
    linear_combination -2*he

theorem natural_right {h : K} (hh : h ≠ 0) (x y u v : K) (h2 : (2 : K) ≠ 0) :
    (segment h x y u v).second 1 = 0 ↔ u+2*v = 3*(y-x)/h := by
  unfold segment Cubic.second
  constructor <;> intro he
  · field_simp [hh]
    apply mul_left_cancel₀ h2
    linear_combination he
  · field_simp [hh] at he
    linear_combination 2*he

end CLRS.MatrixOperations.Splines
