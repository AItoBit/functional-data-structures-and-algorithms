import MaximumFlow.Network
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]

/-- Redirect the arc from a to b through a fresh vertex. The same
transformation applies to capacities and to flows. -/
def splitEdge (a b : V) (f : Matrix V R) : Matrix (Option V) R
  | some u, some v => if u = a ∧ v = b then 0 else f u v
  | some u, none => if u = a then f a b else 0
  | none, some v => if v = b then f a b else 0
  | none, none => 0

def joinEdge (a b : V) (g : Matrix (Option V) R) : Matrix V R :=
  fun u v => if u = a ∧ v = b then g (some a) none else g (some u) (some v)

private theorem sum_remove_cell (a b : V) (f : Matrix V R) (u : V) :
    (∑ v, if u = a ∧ v = b then 0 else f u v) =
      (∑ v, f u v) - (if u = a then f a b else 0) := by
  by_cases h : u = a
  · subst u
    have e (v : V) : (if True ∧ v = b then 0 else f a v) =
        f a v - (if v = b then f a b else 0) := by
      by_cases q : v = b <;> simp [q]
    simp only [eq_self, if_true]
    calc
      _ = ∑ v, (f a v - if v = b then f a b else 0) := Finset.sum_congr rfl fun v _ => by
        simpa using e v
      _ = _ := by rw [Finset.sum_sub_distrib]; simp
  · simp [h]

theorem net_split_old (a b : V) (f : Matrix V R) (u : V) :
    net (splitEdge a b f) (some u) = net f u := by
  rw [net_eq_sub, net_eq_sub, Fintype.sum_option, Fintype.sum_option]
  simp only [splitEdge]
  rw [sum_remove_cell]
  have inn : (∑ v, if v = a ∧ u = b then 0 else f v u) =
      (∑ v, f v u) - (if u = b then f a b else 0) := by
    simpa [and_comm] using sum_remove_cell b a (fun v w => f w v) u
  rw [inn]
  abel

theorem net_split_new (a b : V) (f : Matrix V R) :
    net (splitEdge a b f) none = 0 := by
  rw [net_eq_sub, Fintype.sum_option, Fintype.sum_option]
  simp [splitEdge]

theorem splitEdge_value (a b : V) (f : Matrix V R) (s : V) :
    value (splitEdge a b f) (some s) = value f s := net_split_old a b f s

theorem splitEdge_feasible [Preorder R] {c f : Matrix V R} {s t : V} (a b : V)
    (h : Feasible c f s t) : Feasible (splitEdge a b c) (splitEdge a b f) (some s) (some t) := by
  constructor
  · intro u v
    cases u <;> cases v <;> simp [splitEdge, h.nonneg, apply_ite (fun x : R => 0 ≤ x)]
  · intro u v
    cases u <;> cases v <;> simp [splitEdge]
    · rename_i v
      split <;> simp [h.capacity]
    · rename_i u
      split <;> simp [h.capacity]
    · split <;> simp [h.capacity]
  · intro v hs ht
    cases v with
    | none => exact net_split_new _ _ _
    | some v => rw [net_split_old]; exact h.conserve v (by simpa using hs) (by simpa using ht)

theorem split_join [PartialOrder R] {a b s t : V} {c : Matrix V R} {g : Matrix (Option V) R}
    (h : Feasible (splitEdge a b c) g (some s) (some t)) :
    splitEdge a b (joinEdge a b g) = g := by
  have inf (u : V) (e : u ≠ a) : g (some u) none = 0 :=
    h.zero_of_capacity_zero (by simp [splitEdge, e])
  have outf (v : V) (e : v ≠ b) : g none (some v) = 0 :=
    h.zero_of_capacity_zero (by simp [splitEdge, e])
  have inn (u : V) : g (some u) none = if u = a then g (some a) none else 0 := by
    by_cases q : u = a
    · simp [q]
    · simp [inf u q, q]
  have outn (u : V) : g none (some u) = if u = b then g none (some b) else 0 := by
    by_cases q : u = b
    · simp [q]
    · simp [outf u q, q]
  have same : g none (some b) = g (some a) none := by
    have k := h.conserve none (by simp) (by simp)
    rw [net_eq_sub, Fintype.sum_option, Fintype.sum_option] at k
    have si : (∑ u, g (some u) none) = g (some a) none :=
      (Finset.sum_congr rfl fun u _ => inn u).trans (by simp)
    have so : (∑ u, g none (some u)) = g none (some b) :=
      (Finset.sum_congr rfl fun u _ => outn u).trans (by simp)
    rw [si, so] at k
    exact sub_eq_zero.mp (by simpa only [add_sub_add_left_eq_sub] using k)
  funext u v
  cases u <;> cases v
  · exact (h.zero_of_capacity_zero rfl).symm
  · rename_i v
    rw [outn v]
    simp [splitEdge, joinEdge, same]
  · rename_i u
    rw [inn u]
    simp [splitEdge, joinEdge]
  · rename_i u v
    by_cases q : u = a ∧ v = b
    · simpa [splitEdge, q] using (h.zero_of_capacity_zero (u:=some u) (v:=some v)
        (by simp [splitEdge, q])).symm
    · simp [splitEdge, joinEdge, q]

theorem joinEdge_feasible [PartialOrder R] {a b s t : V} {c : Matrix V R} {g : Matrix (Option V) R}
    (h : Feasible (splitEdge a b c) g (some s) (some t)) :
    Feasible c (joinEdge a b g) s t := by
  constructor
  · intro u v
    unfold joinEdge
    split <;> exact h.nonneg _ _
  · intro u v
    by_cases q : u = a ∧ v = b
    · rcases q with ⟨rfl,rfl⟩
      simpa [joinEdge,splitEdge] using h.capacity (some u) none
    · simpa [joinEdge,splitEdge,q] using h.capacity (some u) (some v)
  · intro v hs ht
    rw [← net_split_old a b, split_join h]
    exact h.conserve _ (by simpa using hs) (by simpa using ht)

theorem splitEdge_maximum_iff [PartialOrder R] {c f : Matrix V R} {s t : V} (a b : V) :
    Maximum (splitEdge a b c) (splitEdge a b f) (some s) (some t) ↔ Maximum c f s t := by
  constructor
  · rintro ⟨hf, hm⟩
    have e : joinEdge a b (splitEdge a b f) = f := by
      funext u v
      by_cases q : u = a ∧ v = b
      · rcases q with ⟨rfl,rfl⟩
        simp [joinEdge,splitEdge]
      · simp [joinEdge,splitEdge,q]
    refine ⟨e ▸ joinEdge_feasible hf, ?_⟩
    intro g hg
    simpa only [splitEdge_value] using hm _ (splitEdge_feasible a b hg)
  · rintro ⟨hf,hm⟩
    refine ⟨splitEdge_feasible a b hf, ?_⟩
    intro g hg
    rw [← split_join hg,splitEdge_value,splitEdge_value]
    exact hm _ (joinEdge_feasible hg)

end CLRS.MaximumFlow
