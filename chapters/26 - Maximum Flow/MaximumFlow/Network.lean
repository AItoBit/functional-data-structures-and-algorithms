import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel

namespace CLRS.MaximumFlow

open scoped BigOperators

abbrev Matrix (V R : Type*) := V → V → R

variable {V R : Type*} [Fintype V] [AddCommGroup R]

/-- Net outflow includes the effects of any arcs entering the source. -/
def net (f : Matrix V R) (u : V) : R := ∑ v, (f u v - f v u)

def value (f : Matrix V R) (s : V) : R := net f s

/-- Box constraints and conservation at all vertices except the terminals.
Missing arcs have capacity zero. -/
structure Feasible [LE R] (c f : Matrix V R) (s t : V) : Prop where
  nonneg : ∀ u v, 0 ≤ f u v
  capacity : ∀ u v, f u v ≤ c u v
  conserve : ∀ v, v ≠ s → v ≠ t → net f v = 0

def Maximum [LE R] (c f : Matrix V R) (s t : V) : Prop :=
  Feasible c f s t ∧ ∀ g, Feasible c g s t → value g s ≤ value f s

theorem net_eq_sub (f : Matrix V R) (u : V) :
    net f u = (∑ v, f u v) - ∑ v, f v u := by
  exact Finset.sum_sub_distrib

theorem sum_net (f : Matrix V R) : ∑ u, net f u = 0 := by
  simp only [net_eq_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

theorem net_add (f g : Matrix V R) (u : V) :
    net (fun x y => f x y + g x y) u = net f u + net g u := by
  simp only [net_eq_sub, Finset.sum_add_distrib]
  abel

theorem zero_feasible [Preorder R] {c : Matrix V R} (h : ∀ u v, 0 ≤ c u v)
    (s t : V) : Feasible c (fun _ _ => 0) s t where
  nonneg _ _ := le_rfl
  capacity := h
  conserve := by simp [net]

theorem Feasible.zero_of_capacity_zero [PartialOrder R] {f c : Matrix V R} {s t : V}
    (h : Feasible c f s t) {u v : V} (e : c u v = 0) : f u v = 0 :=
  le_antisymm (e ▸ h.capacity u v) (h.nonneg u v)

variable [DecidableEq V]

def cutCapacity (c : Matrix V R) (S : Finset V) : R :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, c u v

/-- Net flow over a cut subtracts the flow through all backward arcs. -/
def cutFlow (f : Matrix V R) (S : Finset V) : R :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v - f v u)

theorem cutFlow_eq (f : Matrix V R) (S : Finset V) :
    cutFlow f S = ∑ u ∈ S, net f u := by
  classical
  have split (u : V) :
      net f u = (∑ v ∈ S, (f u v - f v u)) +
        ∑ v ∈ Finset.univ \ S, (f u v - f v u) := by
    unfold net
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have cancel : (∑ u ∈ S, ∑ v ∈ S, (f u v - f v u)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  simp_rw [split]
  rw [Finset.sum_add_distrib, cancel, zero_add]
  rfl

theorem cut_identity [LE R] {f c : Matrix V R} {s t : V} (h : Feasible c f s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) : cutFlow f S = value f s := by
  rw [cutFlow_eq]
  exact Finset.sum_eq_single s (fun v hv hne => h.conserve v hne (fun e => ht (e ▸ hv)))
    (fun hx => (hx hs).elim)

theorem sink_net [LE R] {f c : Matrix V R} {s t : V} (h : Feasible c f s t)
    (ne : s ≠ t) : net f t = -value f s := by
  have sdiff : ((Finset.univ : Finset V).erase s).sum (net f) = net f t := by
    exact Finset.sum_eq_single t (fun v hv hv' =>
      h.conserve v (Finset.mem_erase.mp hv).1 hv')
      (fun he => (he (Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩)).elim)
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset V)) (a := s)
    (f := net f) (Finset.mem_univ s)
  rw [sdiff, sum_net] at he
  exact eq_neg_of_add_eq_zero_left he

section Order
variable [PartialOrder R] [IsOrderedAddMonoid R]

/-- Every feasible flow has value at most the capacity of every terminal cut. -/
theorem weak_duality {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) : value f s ≤ cutCapacity c S := by
  rw [← cut_identity h hs ht]
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.sum_le_sum
  intro v hv
  exact (sub_le_self _ (h.nonneg v u)).trans (h.capacity u v)

/-- Saturated forward arcs and empty reverse arcs certify maximum flow
and minimum cut simultaneously. -/
theorem saturated_certificate {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S)
    (forward : ∀ u ∈ S, ∀ v ∉ S, f u v = c u v)
    (backward : ∀ u ∈ S, ∀ v ∉ S, f v u = 0) :
    value f s = cutCapacity c S ∧ Maximum c f s t ∧
      ∀ T : Finset V, s ∈ T → t ∉ T → cutCapacity c S ≤ cutCapacity c T := by
  have eq : value f s = cutCapacity c S := by
    rw [← cut_identity h hs ht]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    have vn := (Finset.mem_sdiff.mp hv).2
    rw [forward u hu v vn, backward u hu v vn, sub_zero]
  exact ⟨eq, ⟨h, fun _ hg => eq ▸ weak_duality hg hs ht⟩,
    fun _ hT htT => eq ▸ weak_duality h hT htT⟩

end Order

end CLRS.MaximumFlow
