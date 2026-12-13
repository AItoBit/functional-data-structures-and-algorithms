import Greedy.MatroidExamples
import Mathlib.Algebra.Field.ZMod

namespace CLRS.Greedy.AcyclicSubgraphs

open Finset
open scoped BigOperators

variable {E V : Type*} [DecidableEq E]

/-- A column of the unsigned vertex-edge incidence matrix over the binary field. -/
def incidence (incident : E → V → Bool) (e : E) (v : V) : ZMod 2 :=
  if incident e v then 1 else 0

def EvenDegrees (incident : E → V → Bool) (A : Finset E) : Prop :=
  ∀ v, A.sum (fun e => incidence incident e v) = 0

/-- Linear dependence is equivalent to containing a nonempty collection of
edges with all degrees even. This statement also applies to a directed
graph when its arrows are treated as unsigned edges. -/
theorem independent_iff_no_even (incident : E → V → Bool) (A : Finset E) :
    LinearIndepOn (ZMod 2) (incidence incident) (A : Set E) ↔
      ∀ B ⊆ A, EvenDegrees incident B → B = ∅ := by
  change LinearIndependent (ZMod 2) (fun e : A => incidence incident (e : E)) ↔ _
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h B sub even
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    let r : A → ZMod 2 := fun e => if (e : E) ∈ B then 1 else 0
    have combo : (∑ e : A, r e • incidence incident (e : E)) = 0 := by
      ext v
      change ((∑ e : A, r e • incidence incident (e : E)) v) = 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r, ite_mul, one_mul, zero_mul,
        ← sum_filter]
      have ex : (Finset.univ.filter (fun a : A => a.val ∈ B)).image Subtype.val = B := by
        ext y
        constructor
        · intro hy
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
          exact (mem_filter.mp ha).2
        · intro hy
          exact mem_image.mpr ⟨⟨y,sub hy⟩,by simp [hy],rfl⟩
      rw [← sum_image (f := fun e => incidence incident e v) (fun x _ y _ eq => Subtype.ext eq), ex]
      exact even v
    have zero := h r combo ⟨x,sub hx⟩
    simp [r,hx] at zero
  · intro h c zero e
    let B := A.filter (fun x => ∃ a : A, a.val = x ∧ c a ≠ 0)
    have sub : B ⊆ A := filter_subset _ _
    have eq (a : A) : c a = if a.val ∈ B then 1 else 0 := by
      have mem : a.val ∈ B ↔ c a ≠ 0 := by
        constructor
        · intro hm
          obtain ⟨b,be,bc⟩ := (mem_filter.mp hm).2
          have ba : b = a := Subtype.ext be
          simpa [ba] using bc
        · intro hc
          exact mem_filter.mpr ⟨a.property, a,rfl,hc⟩
      have cases : c a = 0 ∨ c a = 1 := by
        have all : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        exact all (c a)
      rcases cases with hc | hc <;> simp [mem,hc]
    have even : EvenDegrees incident B := by
      intro v
      have z := congrFun zero v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at z
      simp only [eq, ite_mul, one_mul, zero_mul, ← sum_filter] at z
      have ex : (Finset.univ.filter (fun a : A => a.val ∈ B)).image Subtype.val = B := by
        ext x
        constructor
        · intro hx
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
          exact (mem_filter.mp ha).2
        · intro hx
          exact mem_image.mpr ⟨⟨x,sub hx⟩,by simp [hx],rfl⟩
      rw [← ex, sum_image (fun x _ y _ eq => Subtype.ext eq)]
      exact z
    simp [eq e,h B sub even]


/-- Even subgraphs obstruct independence. In particular this applies to
the edge set of a directed cycle, whose incident vertices have degree two. -/
theorem dependent_of_even_subset (incident : E → V → Bool) (A B : Finset E)
    (sub : B ⊆ A) (nonempty : B.Nonempty) (even : EvenDegrees incident B) :
    ¬ LinearIndepOn (ZMod 2) (incidence incident) (A : Set E) :=
  fun h => nonempty.ne_empty ((independent_iff_no_even incident A).mp h B sub even)

/-- If every nonempty edge set has a vertex of odd degree, then the
edge columns are independent. In a forest a leaf supplies such a vertex. -/
theorem independent_of_odd_vertex (incident : E → V → Bool) (A : Finset E)
    (odd : ∀ B ⊆ A, B.Nonempty → ∃ v, B.sum (fun e => incidence incident e v) ≠ 0) :
    LinearIndepOn (ZMod 2) (incidence incident) (A : Set E) := by
  apply (independent_iff_no_even incident A).mpr
  intro B sub even
  by_contra ne
  obtain ⟨v,hv⟩ := odd B sub (nonempty_iff_ne_empty.mpr ne)
  exact hv (even v)

/-- Arcs, in order, are 0→1, 1→2, 0→2, 1→0, 2→1.
The only simple directed cycles in this particular digraph are the
two opposite pairs and 0→2→1→0. -/
def directedAcyclic (A : Finset (Fin 5)) : Prop :=
  ¬ ({0,3} : Finset (Fin 5)) ⊆ A ∧
  ¬ ({1,4} : Finset (Fin 5)) ⊆ A ∧
  ¬ ({2,3,4} : Finset (Fin 5)) ⊆ A

instance directedAcyclicDecidable (A : Finset (Fin 5)) : Decidable (directedAcyclic A) := by
  unfold directedAcyclic
  infer_instance

theorem directed_exchange_fails :
    directedAcyclic {3,4} ∧
    directedAcyclic {0,1,2} ∧
    ({3,4} : Finset (Fin 5)).card < ({0,1,2} : Finset (Fin 5)).card ∧
    ∀ x ∈ ({0,1,2} : Finset (Fin 5)), ¬ directedAcyclic (insert x {3,4}) := by decide

def triangleIncident (e v : Fin 3) : Bool :=
  if e = 0 then decide (v = 0 ∨ v = 1)
  else if e = 1 then decide (v = 1 ∨ v = 2)
  else decide (v = 0 ∨ v = 2)

/-- The forward orientation of the triangle is acyclic even though its
three unsigned incidence columns sum to zero. -/
theorem directed_triangle_dependent :
    ¬ LinearIndepOn (ZMod 2) (incidence triangleIncident) (Set.univ : Set (Fin 3)) := by
  have even : EvenDegrees triangleIncident (univ : Finset (Fin 3)) := by
    unfold EvenDegrees
    decide
  simpa only [Finset.coe_univ] using dependent_of_even_subset triangleIncident Finset.univ Finset.univ
    (by simp) (by simp) even


section Weighted

variable [Fintype V]

open FiniteMatroid

def parityIndependent (incident : E → V → Bool) (A : Finset E) :=
  ∀ B ∈ A.powerset, EvenDegrees incident B → B = ∅

instance parityIndependentDecidable (incident : E → V → Bool) (A : Finset E) :
    Decidable (parityIndependent incident A) := by
  unfold parityIndependent EvenDegrees
  infer_instance

theorem parityIndependent_iff (incident : E → V → Bool) (A : Finset E) :
    parityIndependent incident A ↔
      (FiniteMatroid.linear (ZMod 2) (incidence incident)).Indep A := by
  change _ ↔ LinearIndepOn _ _ _
  rw [independent_iff_no_even]
  simp only [parityIndependent,mem_powerset]

/-- An executable independence oracle obtained directly from the parity
characterization. -/
def parityDecidable (incident : E → V → Bool) :
    DecidablePred (FiniteMatroid.linear (ZMod 2) (incidence incident)).Indep :=
  fun A => decidable_of_iff (parityIndependent incident A) (parityIndependent_iff incident A)

def maximumParitySubgraph (incident : E → V → Bool) (w : E → ℕ) (ground : List E) :=
  @FiniteMatroid.greedy E _ (FiniteMatroid.linear (ZMod 2) (incidence incident))
    (parityDecidable incident) w ground

theorem maximumParitySubgraph_spec (incident : E → V → Bool) (w : E → ℕ)
    (ground : List E) (B : Finset E) (sub : B ⊆ ground.toFinset)
    (feasible : parityIndependent incident B) :
    parityIndependent incident (maximumParitySubgraph incident w ground) ∧
      maximumParitySubgraph incident w ground ⊆ ground.toFinset ∧
      B.sum w ≤ (maximumParitySubgraph incident w ground).sum w := by
  obtain ⟨p,h,s⟩ := @FiniteMatroid.greedy_optimal E _ (FiniteMatroid.linear (ZMod 2)
    (incidence incident)) (parityDecidable incident) w ground B
      ((parityIndependent_iff incident B).mp feasible) sub
  exact ⟨(parityIndependent_iff incident _).mpr p,h,s⟩

end Weighted

end CLRS.Greedy.AcyclicSubgraphs
