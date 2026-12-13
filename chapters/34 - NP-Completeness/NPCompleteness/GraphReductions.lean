import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators
namespace CLRS.NPCompleteness

structure Graph (V : Type) where
  edge : V → V → Bool
  symm : ∀ u v, edge u v = edge v u
  loopless : ∀ u, edge u u = false

variable {V : Type} [Fintype V] [DecidableEq V]

def Graph.complement (G : Graph V) : Graph V :=
  ⟨fun u v => decide (u ≠ v) && !G.edge u v,
    fun u v => by simp [G.symm u v,ne_comm],
    by simp⟩

def Clique (G : Graph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.edge u v = true

def Independent (G : Graph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.edge u v = false

def Cover (G : Graph V) (S : Finset V) : Prop :=
  ∀ u v, G.edge u v = true → u ∈ S ∨ v ∈ S

theorem clique_independent (G : Graph V) (S : Finset V) :
    Clique G S ↔ Independent G.complement S := by
  constructor <;> intro h u hu v hv ne <;> simpa [Graph.complement,ne] using h u hu v hv ne

theorem independent_cover (G : Graph V) (S : Finset V) :
    Independent G S ↔ Cover G (Finset.univ \ S) := by
  constructor
  · intro h u v e
    by_cases hu : u ∈ S
    · right
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
      intro hv
      have ne : u ≠ v := by
        intro eq
        subst v
        rw [G.loopless] at e
        contradiction
      rw [h u hu v hv ne] at e
      contradiction
    · exact Or.inl (by simp [hu])
  · intro h u hu v hv ne
    cases e : G.edge u v
    · rfl
    · simpa [hu,hv] using h u v e

theorem clique_to_cover (G : Graph V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∃ S, Clique G S ∧ k ≤ S.card) ↔
      ∃ S, Cover G.complement S ∧ S.card ≤ Fintype.card V-k := by
  classical
  have comp (S : Finset V) :
      (Finset.univ \ S).card + S.card = Fintype.card V := by
    simpa using Finset.card_sdiff_add_card_eq_card (s:=S) (t:=Finset.univ) (Finset.subset_univ S)
  constructor
  · rintro ⟨S,h,card⟩
    exact ⟨_,(independent_cover _ _).mp ((clique_independent _ _).mp h),by have := comp S; omega⟩
  · rintro ⟨S,h,card⟩
    have e : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
    refine ⟨Finset.univ \ S,(clique_independent _ _).mpr ((independent_cover _ _).mpr ?_),
      by have := comp S; omega⟩
    rwa [e]

structure Literal (V : Type) where
  var : V
  positive : Bool
  deriving DecidableEq

def Literal.sat (a : V → Bool) (l : Literal V) : Prop := a l.var = l.positive

/-- Two chosen clause occurrences can coexist in one Boolean assignment. -/
def Compatible [DecidableEq V] (a b : Literal V) : Prop :=
  a.var ≠ b.var ∨ a.positive = b.positive
 
instance [DecidableEq V] (a b : Literal V) : Decidable (Compatible a b) :=
  inferInstanceAs (Decidable (a.var ≠ b.var ∨ a.positive = b.positive))

def occurrenceGraph [DecidableEq V] {m : ℕ} (f : Fin m → List (Literal V)) :
    Graph (Σ i, Fin (f i).length) :=
  ⟨fun u v => decide (u.1 ≠ v.1 ∧ Compatible ((f u.1).get u.2) ((f v.1).get v.2)),
    fun u v => by simp [Compatible,ne_comm,eq_comm, and_comm],
    by simp⟩

theorem sat_to_clique [DecidableEq V] {m : ℕ} (f : Fin m → List (Literal V)) :
    (∃ a : V → Bool, ∀ i, ∃ l ∈ f i, l.sat a) ↔
      ∃ S : Finset (Σ i, Fin (f i).length), Clique (occurrenceGraph f) S ∧ m ≤ S.card := by
  classical
  constructor
  · rintro ⟨a,h⟩
    have choice (i : Fin m) : ∃ j : Fin (f i).length, ((f i).get j).sat a := by
      obtain ⟨l,hl,hs⟩ := h i
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
      exact ⟨j,hs⟩
    choose j hj using choice
    let pick (i : Fin m) : Σ i : Fin m, Fin (f i).length := ⟨i,j i⟩
    have inj : Function.Injective pick := fun x y h => congrArg Sigma.fst h
    refine ⟨Finset.univ.image pick,?_ ,?_⟩
    · intro u hu v hv ne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      have diff : i ≠ k := fun e => ne (congrArg pick e)
      refine decide_eq_true ⟨diff,?_⟩
      by_cases vv : ((f i).get (j i)).var = ((f k).get (j k)).var
      · exact Or.inr ((hj i).symm.trans ((congrArg a vv).trans (hj k)))
      · exact Or.inl vv
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · rintro ⟨S,h,c⟩
    have inj : Set.InjOn (Sigma.fst : (Σ i, Fin (f i).length) → Fin m) ↑S := by
      intro u hu v hv eq
      by_contra ne
      exact (of_decide_eq_true (h u hu v hv ne)).1 eq
    have full : S.image Sigma.fst = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rwa [Finset.card_image_of_injOn inj,Finset.card_univ,Fintype.card_fin]
    let a (v : V) := decide (∃ x ∈ S, ((f x.1).get x.2).var=v ∧ ((f x.1).get x.2).positive=true)
    refine ⟨a,fun i => ?_⟩
    have hi : i ∈ S.image Sigma.fst := full.symm ▸ Finset.mem_univ _
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    let l := (f x.1).get x.2
    refine ⟨l,List.get_mem _ _,?_⟩
    unfold Literal.sat
    cases e : l.positive
    ·
      apply decide_eq_false
      rintro ⟨y,hy,eq,yes⟩
      have ne : x ≠ y := by
        intro same
        subst y
        change l.positive = true at yes
        simp_all
      have comp : Compatible l ((f y.1).get y.2) := (of_decide_eq_true (h x hx y hy ne)).2
      exact comp.elim (fun n => n eq.symm) (fun same => by rw [e,yes] at same; contradiction)
    ·
      apply decide_eq_true
      exact ⟨x,hx,rfl,e⟩

end CLRS.NPCompleteness
