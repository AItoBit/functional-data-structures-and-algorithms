import LinearProgramming.Modeling

open Matrix
namespace CLRS.LinearProgramming

variable {m n K : Type} [Fintype m] [Fintype n] [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

/-- Auxiliary variable is in the left summand. Its column is −1. -/
def Program.auxiliary (P : Program m n K) : Program m (Unit ⊕ n) K :=
  ⟨fun i j => Sum.elim (fun _ => -1) (P.A i) j, P.b, Sum.elim (fun _ => -1) (fun _ => 0)⟩

theorem auxiliary_objective (P : Program m n K) (t : K) (x : n → K) :
    P.auxiliary.c ⬝ᵥ Sum.elim (fun _ => t) x = -t := by
  simp [Program.auxiliary,dotProduct,Fintype.sum_sum_type]

theorem auxiliary_feasible (P : Program m n K) (t : K) (x : n → K) :
    P.auxiliary.Feasible (Sum.elim (fun _ => t) x) ↔
      0 ≤ t ∧ 0 ≤ x ∧ ∀ i, (P.A *ᵥ x) i - t ≤ P.b i := by
  have a : ∀ i, (P.auxiliary.A *ᵥ Sum.elim (fun _ => t) x) i = (P.A *ᵥ x) i - t := by
    intro i
    simp [Program.auxiliary,mulVec,dotProduct,Fintype.sum_sum_type,sub_eq_neg_add]
  constructor
  · intro h
    exact ⟨h.1 (Sum.inl ()),fun j => h.1 (Sum.inr j),fun i => a i ▸ h.2 i⟩
  · rintro ⟨ht,hx,hs⟩
    refine ⟨?_,fun i => (a i).symm ▸ hs i⟩
    intro j
    cases j with
    | inl u => exact ht
    | inr j => exact hx j

theorem phase_one_zero (P : Program m n K) :
    (∃ x, P.Feasible x) ↔ ∃ z, P.auxiliary.Feasible z ∧ P.auxiliary.c ⬝ᵥ z = 0 := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨Sum.elim (fun _ => 0) x,(auxiliary_feasible P 0 x).mpr ?_,?_⟩
    · exact ⟨le_rfl,h.1,fun i => by simpa using h.2 i⟩
    · simp [auxiliary_objective]
  · rintro ⟨z,hz,hobj⟩
    let t := z (Sum.inl ())
    let x := z ∘ Sum.inr
    have eq : z = Sum.elim (fun _ => t) x := by
      funext j
      cases j with
      | inl u => cases u; rfl
      | inr j => rfl
    rw [eq,auxiliary_objective,neg_eq_zero] at hobj
    rw [eq] at hz
    obtain ⟨_,hx,ha⟩ := (auxiliary_feasible P t x).mp hz
    exact ⟨x,hx,fun i => by simpa [hobj] using ha i⟩

theorem auxiliary_has_feasible (P : Program m n K) : ∃ z, P.auxiliary.Feasible z := by
  let t := ∑ i, max 0 (-P.b i)
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => le_max_left _ _
  refine ⟨Sum.elim (fun _ => t) 0,(auxiliary_feasible P t 0).mpr ⟨ht,le_rfl,?_⟩⟩
  intro i
  have bound : -P.b i ≤ t := (le_max_right _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (-P.b j)) (Finset.mem_univ i))
  rw [mulVec_zero]
  change 0 - t ≤ P.b i
  linarith

theorem phase_one_infeasible (P : Program m n K) {z : Unit ⊕ n → K}
    (ho : P.auxiliary.Optimal z) (negative : P.auxiliary.c ⬝ᵥ z < 0) :
    ¬ ∃ x, P.Feasible x := by
  intro hx
  obtain ⟨w,hw,eq⟩ := (phase_one_zero P).mp hx
  have bound := ho.2 w hw
  rw [eq] at bound
  exact (not_lt_of_ge bound) negative

end CLRS.LinearProgramming
