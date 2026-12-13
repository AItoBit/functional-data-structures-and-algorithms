import MaximumFlow.Network
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [CommRing R]

theorem net_scale (a : R) (f : Matrix V R) (u : V) :
    net (fun x y => a * f x y) u = a * net f u := by
  simp only [net, Finset.mul_sum, mul_sub]

/-- The linear program uses the arc entries as variables, with a balance row
at each internal vertex. -/
def LinearConstraints [LE R] (c x : Matrix V R) (s t : V) : Prop :=
  (∀ u v, 0 ≤ x u v ∧ x u v ≤ c u v) ∧
  ∀ v, v ≠ s → v ≠ t → (∑ w, x v w) = ∑ w, x w v

def linearObjective (x : Matrix V R) (s : V) : R :=
  (∑ w, x s w) - ∑ w, x w s

theorem feasible_iff_linearConstraints [LE R] (c f : Matrix V R) (s t : V) :
    Feasible c f s t ↔ LinearConstraints c f s t := by
  constructor
  · intro h
    exact ⟨fun u v => ⟨h.nonneg u v, h.capacity u v⟩,
      fun v hs ht => sub_eq_zero.mp (net_eq_sub f v ▸ h.conserve v hs ht)⟩
  · intro h
    exact ⟨fun u v => (h.1 u v).1, fun u v => (h.1 u v).2,
      fun v hs ht => (net_eq_sub f v).trans (sub_eq_zero.mpr (h.2 v hs ht))⟩

theorem value_eq_linearObjective (x : Matrix V R) (s : V) :
    value x s = linearObjective x s := net_eq_sub _ _

theorem maximum_iff_linearOptimum [LE R] (c f : Matrix V R) (s t : V) :
    Maximum c f s t ↔
      LinearConstraints c f s t ∧
        ∀ x, LinearConstraints c x s t → linearObjective x s ≤ linearObjective f s := by
  simp only [Maximum, feasible_iff_linearConstraints, value_eq_linearObjective]

variable [PartialOrder R] [IsOrderedRing R]

/-- Feasible flows are closed under convex combinations. -/
theorem Feasible.convex {c f g : Matrix V R} {s t : V} (hf : Feasible c f s t)
    (hg : Feasible c g s t) {a : R} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Feasible c (fun u v => a * f u v + (1 - a) * g u v) s t where
  nonneg u v :=
    add_nonneg (mul_nonneg ha (hf.nonneg u v)) (mul_nonneg (sub_nonneg.mpr ha') (hg.nonneg u v))
  capacity u v := by
    calc
      _ ≤ a * c u v + (1 - a) * c u v :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.capacity u v) ha)
          (mul_le_mul_of_nonneg_left (hg.capacity u v) (sub_nonneg.mpr ha'))
      _ = c u v := by ring
  conserve v hv hs := by
    rw [net_add, net_scale, net_scale, hf.conserve v hv hs, hg.conserve v hv hs]
    simp

omit [PartialOrder R] [IsOrderedRing R] in
theorem value_convex (f g : Matrix V R) (s : V) (a : R) :
    value (fun u v => a * f u v + (1 - a) * g u v) s =
      a * value f s + (1 - a) * value g s := by
  simp only [value, net_add, net_scale]

end CLRS.MaximumFlow
