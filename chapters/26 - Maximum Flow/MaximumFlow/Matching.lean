import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists

namespace CLRS.MaximumFlow.Matching

def IsMatching {L R : Type} (m : Finset (L × R)) : Prop :=
  ∀ a ∈ m, ∀ b ∈ m, a.1 = b.1 ∨ a.2 = b.2 → a = b

instance {L R : Type} [DecidableEq L] [DecidableEq R] (m : Finset (L × R)) :
    Decidable (IsMatching m) := by
  unfold IsMatching
  infer_instance

theorem empty_matching {L R : Type} : IsMatching (∅ : Finset (L × R)) := by
  simp [IsMatching]

def Maximum {L R : Type} (g m : Finset (L × R)) : Prop :=
  m ⊆ g ∧ IsMatching m ∧ ∀ t ⊆ g, IsMatching t → t.card ≤ m.card

def largest {α : Type} (score : α → ℕ) : α → List α → α
  | start, [] => start
  | start, x :: xs => largest score (if score start ≤ score x then x else start) xs

theorem largest_spec {α : Type} (score : α → ℕ) (start : α) (xs : List α) :
    largest score start xs ∈ start :: xs ∧
      ∀ x ∈ start :: xs, score x ≤ score (largest score start xs) := by
  induction xs generalizing start with
  | nil => simp [largest]
  | cons x xs ih =>
    by_cases h : score start ≤ score x
    · simp only [largest, if_pos h]
      obtain ⟨mem, bound⟩ := ih x
      refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.trans (bound x List.mem_cons_self)
      · exact bound y hy
    · simp only [largest, if_neg h]
      obtain ⟨mem, bound⟩ := ih start
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp mem with e | e
        · exact List.mem_cons.mpr (.inl e)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact bound _ List.mem_cons_self
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact (Nat.le_of_not_ge h).trans (bound _ List.mem_cons_self)
          · exact bound _ (List.mem_cons_of_mem _ hy)

/-- Executable exhaustive reference. Each candidate is a subset of the
listed edges, and parallel repetitions in the input are collapsed. -/
def candidates {L R : Type} [DecidableEq L] [DecidableEq R] (g : List (L × R)) :
    List (Finset (L × R)) :=
  (g.sublists.map List.toFinset).filter (fun m => decide (IsMatching m))

theorem candidates_membership {L R : Type} [DecidableEq L] [DecidableEq R]
    (g : List (L × R)) (m : Finset (L × R)) :
    m ∈ candidates g ↔ m ⊆ g.toFinset ∧ IsMatching m := by
  constructor
  · intro hm
    obtain ⟨inList, hgood⟩ := List.mem_filter.mp hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inList
    refine ⟨fun x hx => List.mem_toFinset.mpr ?_, of_decide_eq_true hgood⟩
    exact (List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hx)
  · rintro ⟨incl,good⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ?_, decide_eq_true good⟩
    refine ⟨g.filter (fun x => decide (x ∈ m)), List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (incl hx),hx⟩⟩

def solve {L R : Type} [DecidableEq L] [DecidableEq R] (g : List (L × R)) : Finset (L × R) :=
  largest Finset.card ∅ (candidates g)

theorem solve_maximum {L R : Type} [DecidableEq L] [DecidableEq R] (g : List (L × R)) :
    Maximum g.toFinset (solve g) := by
  have ⟨mem,bound⟩ := largest_spec Finset.card ∅ (candidates g)
  change solve g ∈ ∅ :: candidates g at mem
  have h : solve g ∈ candidates g :=
    (List.mem_cons.mp mem).elim (fun e => e.symm ▸ (candidates_membership _ _).mpr
      ⟨Finset.empty_subset _,empty_matching⟩) id
  obtain ⟨incl,good⟩ := (candidates_membership _ _).mp h
  exact ⟨incl,good,fun t h good => bound t (List.mem_cons_of_mem _
    ((candidates_membership _ _).mpr ⟨h,good⟩))⟩

def demo : List (Fin 3 × Fin 3) := [(0,0),(0,1),(1,0),(2,2)]

theorem demo_size : (solve demo).card = 3 := by decide

end CLRS.MaximumFlow.Matching
