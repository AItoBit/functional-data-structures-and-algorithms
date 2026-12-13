import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

namespace CLRS.ApproximationAlgorithms.VertexCover

abbrev Edge (V : Type) := V × V

def Covers [DecidableEq V] (C : Finset V) (E : List (Edge V)) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

def Independent (e f : Edge V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

structure State (V : Type) where
  cover : Finset V
  chosen : List (Edge V)

def empty : State V := ⟨∅, []⟩

/-- This edge-list scan skips the edges deleted by the textbook algorithm.
The order of the edge list fixes the arbitrary choice of a remaining edge. -/
def addEdge [DecidableEq V] (s : State V) (e : Edge V) : State V :=
  if e.1 ∈ s.cover ∨ e.2 ∈ s.cover then s
  else ⟨insert e.1 (insert e.2 s.cover),e :: s.chosen⟩

def compute [DecidableEq V] (E : List (Edge V)) : State V :=
  E.foldl addEdge empty

def State.Valid [DecidableEq V] (s : State V) : Prop :=
  (∀ v, v ∈ s.cover ↔ ∃ e ∈ s.chosen, v=e.1 ∨ v=e.2) ∧
  s.chosen.Pairwise Independent ∧ s.cover.card = 2*s.chosen.length

theorem empty_valid [DecidableEq V] : (empty : State V).Valid := by
  simp [empty,State.Valid]

theorem cover_mono [DecidableEq V] (s : State V) (e : Edge V) :
    s.cover ⊆ (addEdge s e).cover := by
  intro v hv
  unfold addEdge
  split
  · exact hv
  · simp [hv]

theorem added_covered [DecidableEq V] (s : State V) (e : Edge V) :
    e.1 ∈ (addEdge s e).cover ∨ e.2 ∈ (addEdge s e).cover := by
  unfold addEdge
  split
  · assumption
  · simp

theorem addEdge_valid [DecidableEq V] (s : State V) (e : Edge V)
    (hs : s.Valid) (simple : e.1 ≠ e.2) : (addEdge s e).Valid := by
  unfold addEdge
  split
  · exact hs
  · rename_i h
    obtain ⟨he1,he2⟩ := not_or.mp h
    obtain ⟨hmem,hpair,hcard⟩ := hs
    refine ⟨?_,?_,?_⟩
    · intro v
      simp only [Finset.mem_insert,List.mem_cons]
      constructor
      · rintro (eq | eq | hv)
        · exact ⟨e,Or.inl rfl,Or.inl eq⟩
        · exact ⟨e,Or.inl rfl,Or.inr eq⟩
        · obtain ⟨f,hf,eq⟩ := (hmem v).mp hv
          exact ⟨f,Or.inr hf,eq⟩
      · rintro ⟨f,rfl | hf,eq⟩
        · exact eq.elim Or.inl (fun eq => Or.inr (Or.inl eq))
        · exact Or.inr (Or.inr ((hmem v).mpr ⟨f,hf,eq⟩))
    · apply List.pairwise_cons.mpr
      refine ⟨fun f hf => ?_,hpair⟩
      exact ⟨fun eq => he1 ((hmem _).mpr ⟨f,hf,Or.inl eq⟩),
        fun eq => he1 ((hmem _).mpr ⟨f,hf,Or.inr eq⟩),
        fun eq => he2 ((hmem _).mpr ⟨f,hf,Or.inl eq⟩),
        fun eq => he2 ((hmem _).mpr ⟨f,hf,Or.inr eq⟩)⟩
    · change (insert e.1 (insert e.2 s.cover)).card = 2*(e :: s.chosen).length
      rw [Finset.card_insert_of_not_mem (by simp [simple,he1]),Finset.card_insert_of_not_mem he2,hcard]
      simp only [List.length_cons]
      omega

theorem fold_valid [DecidableEq V] (E : List (Edge V)) (s : State V)
    (hs : s.Valid) (simple : ∀ e ∈ E, e.1 ≠ e.2) : (E.foldl addEdge s).Valid := by
  induction E generalizing s with
  | nil => exact hs
  | cons e E ih =>
    exact ih _ (addEdge_valid _ _ hs (simple e (by simp)))
      (fun f hf => simple f (List.mem_cons_of_mem _ hf))

theorem fold_mono [DecidableEq V] (E : List (Edge V)) (s : State V) :
    s.cover ⊆ (E.foldl addEdge s).cover := by
  induction E generalizing s with
  | nil => exact fun _ h => h
  | cons e E ih => exact (cover_mono s e).trans (ih _)

theorem fold_covers [DecidableEq V] (E : List (Edge V)) (s : State V) :
    Covers (E.foldl addEdge s).cover E := by
  intro f hf
  induction E generalizing s with
  | nil => simp at hf
  | cons e E ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (added_covered s f).imp (fun h => fold_mono E (addEdge s f) h) (fun h => fold_mono E (addEdge s f) h)
    · exact ih _ hf

theorem fold_chosen [DecidableEq V] (E : List (Edge V)) (s : State V)
    {e : Edge V} (he : e ∈ (E.foldl addEdge s).chosen) :
    e ∈ E ∨ e ∈ s.chosen := by
  induction E generalizing s with
  | nil => exact Or.inr he
  | cons f E ih =>
    rcases ih (addEdge s f) he with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · unfold addEdge at h
      split at h
      · exact Or.inr h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_cons_self)
        · exact Or.inr h

/-- Pairwise-disjoint edges each consume a distinct vertex of any cover. -/
theorem matching_lower [DecidableEq V] (M : List (Edge V)) (C : Finset V)
    (matching : M.Pairwise Independent) (cover : Covers C M) : M.length ≤ C.card := by
  induction M generalizing C with
  | nil => simp
  | cons e M ih =>
    let v := if e.1 ∈ C then e.1 else e.2
    have hm : v ∈ C := by
      unfold v
      split
      · assumption
      · exact (cover e (by simp)).resolve_left (by assumption)
    have hv : v=e.1 ∨ v=e.2 := by unfold v; split <;> simp
    have tail : Covers (C.erase v) M := by
      intro f hf
      have disj := (List.pairwise_cons.mp matching).1 f hf
      have d1 : v ≠ f.1 := hv.elim (fun h => h.symm ▸ disj.1) (fun h => h.symm ▸ disj.2.2.1)
      have d2 : v ≠ f.2 := hv.elim (fun h => h.symm ▸ disj.2.1) (fun h => h.symm ▸ disj.2.2.2)
      exact (cover f (List.mem_cons_of_mem _ hf)).imp
        (fun h => Finset.mem_erase.mpr ⟨d1.symm,h⟩)
        (fun h => Finset.mem_erase.mpr ⟨d2.symm,h⟩)
    have low := ih _ (List.pairwise_cons.mp matching).2 tail
    have card := Finset.card_erase_of_mem hm
    have pos := Finset.card_pos.mpr ⟨v,hm⟩
    simp only [List.length_cons]
    omega

theorem matching_maximal [DecidableEq V] (E : List (Edge V))
    (simple : ∀ e ∈ E, e.1 ≠ e.2) :
    (compute E).chosen.Pairwise Independent ∧
      (∀ e ∈ (compute E).chosen, e ∈ E) ∧
      ∀ e ∈ E, ∃ f ∈ (compute E).chosen, ¬ Independent e f := by
  have inv := fold_valid E empty empty_valid simple
  refine ⟨inv.2.1,fun e he => (fold_chosen E empty he).resolve_right (by simp [empty]),?_⟩
  intro e he
  rcases fold_covers E empty e he with h | h
  · obtain ⟨f,hf,eq⟩ := (inv.1 e.1).mp h
    exact ⟨f,hf,fun disj => eq.elim disj.1 disj.2.1⟩
  · obtain ⟨f,hf,eq⟩ := (inv.1 e.2).mp h
    exact ⟨f,hf,fun disj => eq.elim disj.2.2.1 disj.2.2.2⟩

theorem two_approx [DecidableEq V] (E : List (Edge V))
    (simple : ∀ e ∈ E, e.1 ≠ e.2) (C : Finset V) (c : Covers C E) :
    Covers (compute E).cover E ∧ (compute E).cover.card ≤ 2*C.card := by
  have inv := fold_valid E empty empty_valid simple
  have low := matching_lower (compute E).chosen C inv.2.1 fun e he =>
    c e ((fold_chosen E empty he).resolve_right (by simp [empty]))
  exact ⟨fold_covers E empty,inv.2.2.trans_le (Nat.mul_le_mul_left 2 low)⟩

/-- The scan inspects one edge per recursion step, assuming constant-time mark queries. -/
def inspections : List (Edge V) → ℕ
  | [] => 0
  | _::E => inspections E+1

theorem inspections_exact (E : List (Edge V)) : inspections E = E.length := by
  induction E <;> simp [inspections, *]

end CLRS.ApproximationAlgorithms.VertexCover
