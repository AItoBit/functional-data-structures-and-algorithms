import MaximumFlow.Network

namespace CLRS.MaximumFlow

open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R] [LinearOrder R]
  [IsOrderedAddMonoid R]

/-- Capacity reachability, including the empty path. -/
inductive PositiveReach (c : Matrix V R) : V → V → Prop
  | refl (a : V) : PositiveReach c a a
  | edge {a b : V} : 0 < c a b → PositiveReach c a b
  | trans {a b d : V} : PositiveReach c a b → PositiveReach c b d → PositiveReach c a d

omit [IsOrderedAddMonoid R] in
private theorem cutFlow_zero_of_excludes {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    {A : Finset V} (hs : s ∉ A) (ht : t ∉ A) : cutFlow f A = 0 := by
  rw [cutFlow_eq]
  exact Finset.sum_eq_zero fun v hv => h.conserve v (fun q => hs (q ▸ hv)) (fun q => ht (q ▸ hv))

omit [DecidableEq V] [IsOrderedAddMonoid R] in
private theorem zero_arc_of_not_positive {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    {u v : V} (nc : ¬ 0 < c u v) : f u v = 0 :=
  le_antisymm (h.capacity u v |>.trans (le_of_not_gt nc)) (h.nonneg u v)

private theorem outgoing_zero_implies_incoming {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    {A : Finset V} (balance : cutFlow f A = 0)
    (out : ∀ u ∈ A, ∀ v ∉ A, f u v = 0) :
    ∀ u ∈ A, ∀ v ∉ A, f v u = 0 := by
  unfold cutFlow at balance
  have e : (∑ u ∈ A, ∑ v ∈ Finset.univ \ A, (f u v - f v u)) =
      -(∑ u ∈ A, ∑ v ∈ Finset.univ \ A, f v u) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [out u hu v (Finset.mem_sdiff.mp hv).2, zero_sub]
  rw [e, neg_eq_zero] at balance
  have row := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => h.nonneg v u).mp balance
  intro u hu v hv
  exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => h.nonneg w u).mp
    (row u hu) v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)

private theorem incoming_zero_implies_outgoing {c f : Matrix V R} {s t : V} (h : Feasible c f s t)
    {A : Finset V} (balance : cutFlow f A = 0)
    (inn : ∀ u ∈ A, ∀ v ∉ A, f v u = 0) :
    ∀ u ∈ A, ∀ v ∉ A, f u v = 0 := by
  unfold cutFlow at balance
  have e : (∑ u ∈ A, ∑ v ∈ Finset.univ \ A, (f u v - f v u)) =
      ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, f u v := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [inn u hu v (Finset.mem_sdiff.mp hv).2, sub_zero]
  rw [e] at balance
  have row := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => h.nonneg u v).mp balance
  intro u hu v hv
  exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => h.nonneg u w).mp
    (row u hu) v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)

/-- An optimal flow can be chosen to avoid vertices on no positive-capacity
source-to-sink walk. Separate components may contain circulations, which
are discarded without changing the through-flow. -/
theorem prune_irrelevant {c f : Matrix V R} {s t : V} (h : Maximum c f s t) :
    ∃ g, Maximum c g s t ∧ value g s = value f s ∧
      ∀ u, ¬ (PositiveReach c s u ∧ PositiveReach c u t) → ∀ v, g u v = 0 ∧ g v u = 0 := by
  classical
  by_cases rt : PositiveReach c s t
  · let U : Finset V := Finset.univ.filter fun v => ¬ PositiveReach c s v
    let W : Finset V := Finset.univ.filter fun v => ¬ PositiveReach c v t
    have huS : s ∉ U := by simp [U, PositiveReach.refl]
    have huT : t ∉ U := by simp [U, rt]
    have hwS : s ∉ W := by simp [W, rt]
    have hwT : t ∉ W := by simp [W, PositiveReach.refl]
    have ui : ∀ u ∈ U, ∀ v ∉ U, f v u = 0 := by
      intro u hu v hv
      have ur : ¬ PositiveReach c s u := by simpa [U] using hu
      have vr : PositiveReach c s v := by simpa [U] using hv
      exact zero_arc_of_not_positive h.1 (fun e => ur (vr.trans (.edge e)))
    have uo := incoming_zero_implies_outgoing h.1 (cutFlow_zero_of_excludes h.1 huS huT) ui
    have wo : ∀ u ∈ W, ∀ v ∉ W, f u v = 0 := by
      intro u hu v hv
      have ur : ¬ PositiveReach c u t := by simpa [W] using hu
      have vr : PositiveReach c v t := by simpa [W] using hv
      exact zero_arc_of_not_positive h.1 (fun e => ur ((PositiveReach.edge e).trans vr))
    have wi := outgoing_zero_implies_incoming h.1 (cutFlow_zero_of_excludes h.1 hwS hwT) wo
    let good := fun v => PositiveReach c s v ∧ PositiveReach c v t
    let g : Matrix V R := fun u v => if good u ∧ good v then f u v else 0
    have keep (u : V) (hu : good u) (v : V) : g u v = f u v ∧ g v u = f v u := by
      by_cases hg : good v
      · simp [g, hu, hg]
      · have Uv : v ∈ U ∨ v ∈ W := by
          simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and]
          exact not_and_or.mp hg
        have uU : u ∉ U := by simp [U,hu.1]
        have uW : u ∉ W := by simp [W,hu.2]
        rcases Uv with vv | vv
        · simp [g, hg, ui v vv u uU, uo v vv u uU]
        · simp [g, hg, wi v vv u uW, wo v vv u uW]
    have net_good (v : V) (e : good v) : net g v = net f v := by
      unfold net
      exact Finset.sum_congr rfl fun u _ => congrArg₂ (· - ·) (keep v e u).1 (keep v e u).2
    have eq : value g s = value f s := net_good s ⟨.refl _, rt⟩
    refine ⟨g, ⟨?_, fun v hv => eq.symm ▸ h.2 v hv⟩, eq, ?_⟩
    · constructor
      · intro u v; simp [g, apply_ite (fun x : R => 0 ≤ x), h.1.nonneg]
      · intro u v
        by_cases e : good u ∧ good v
        · simp [g,e,h.1.capacity]
        · simpa [g,e] using (h.1.nonneg u v).trans (h.1.capacity u v)
      · intro v hs ht
        by_cases e : good v
        · rw [net_good v e]; exact h.1.conserve v hs ht
        · simp [net, g, e]
    · intro u hu v; simp [good, g, hu]
  · let A : Finset V := Finset.univ.filter (PositiveReach c s)
    have hs : s ∈ A := by simp [A, PositiveReach.refl]
    have ht : t ∉ A := by simp [A, rt]
    have capacity_zero : cutCapacity c A = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have ur : PositiveReach c s u := by simpa [A] using hu
      have vr : ¬ PositiveReach c s v := by simpa [A] using (Finset.mem_sdiff.mp hv).2
      exact le_antisymm (le_of_not_gt fun e => vr (ur.trans (.edge e)))
        ((h.1.nonneg u v).trans (h.1.capacity u v))
    have zero := zero_feasible (fun u v => (h.1.nonneg u v).trans (h.1.capacity u v)) s t
    have optimal : Maximum c (fun _ _ => 0) s t := by
      refine ⟨zero, fun g hg => ?_⟩
      simpa [capacity_zero, value, net] using weak_duality hg hs ht
    have e := le_antisymm (h.2 _ zero) (optimal.2 _ h.1)
    exact ⟨_, optimal, e, by simp⟩

end CLRS.MaximumFlow
