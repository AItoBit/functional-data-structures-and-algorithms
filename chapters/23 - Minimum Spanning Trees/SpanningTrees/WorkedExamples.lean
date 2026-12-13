import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import SpanningTrees.Prim
import SpanningTrees.Kruskal
import Mathlib.Data.Fin.VecNotation

namespace CLRS.SpanningTrees.WorkedExamples

def figureEnds : Fin 14 → Fin 9 × Fin 9 :=
  ![(0,1),(0,7),(1,2),(1,7),(2,3),(2,5),(2,8),(3,4),(3,5),(4,5),(5,6),(6,7),(6,8),(7,8)]

def figureWeights : Fin 14 → ℤ :=
  ![4,8,8,11,7,4,2,9,14,10,2,1,6,7]

def figureKruskal : Finset (Fin 14) := kruskal figureEnds figureWeights (List.finRange 14)
def figurePrim : Finset (Fin 14) := prim figureEnds figureWeights (List.finRange 14) 0

def figureResult : List ℕ × List ℕ × ℤ × ℤ :=
  (((List.finRange 14).filter (· ∈ figureKruskal)).map Fin.val,
    ((List.finRange 14).filter (· ∈ figurePrim)).map Fin.val,
    weight figureWeights figureKruskal,weight figureWeights figurePrim)

#eval figureResult

/-- Two halves {0,1} and {2,3} force both expensive internal edges in
Borden's algorithm. Three inexpensive cross edges already connect all
four vertices. -/
def splitEnds : Fin 5 → Fin 4 × Fin 4 := ![(0,1),(2,3),(0,2),(1,2),(0,3)]
def splitWeights : Fin 5 → ℤ := ![9,9,1,2,3]

def bordenTree : Finset (Fin 5) := {0,1,2}
def lighter : Finset (Fin 5) := {2,3,4}

theorem split_weights : weight splitWeights bordenTree = 19 ∧ weight splitWeights lighter = 6 := by
  decide

theorem lighter_connected : Connected splitEnds lighter := by
  have r₂ : Reach splitEnds lighter 2 0 := .edge (e:=2) (by decide) (.inr rfl)
  have edge₁ : Reach splitEnds lighter 1 2 := .edge (e:=3) (by decide) (.inl rfl)
  have r₁ : Reach splitEnds lighter 1 0 :=
    edge₁.trans r₂
  have r₃ : Reach splitEnds lighter 3 0 := .edge (e:=4) (by decide) (.inr rfl)
  have root (x : Fin 4) : Reach splitEnds lighter x 0 := by
    have choices : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      have h := x.isLt
      have p : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
      rcases p with p | p | p | p
      · exact .inl (Fin.ext p)
      · exact .inr (.inl (Fin.ext p))
      · exact .inr (.inr (.inl (Fin.ext p)))
      · exact .inr (.inr (.inr (Fin.ext p)))
    rcases choices with h | h | h | h
    · subst x; exact .refl _ _ _
    · subst x; exact r₁
    · subst x; exact r₂
    · subst x; exact r₃
  intro x y
  exact (root x).trans (root y).symm

theorem borden_not_optimal : ¬ Optimal splitEnds splitWeights Finset.univ bordenTree := by
  intro opt
  obtain ⟨t,sub,tree⟩ := spanning_tree_exists lighter_connected
  have ww : weight splitWeights t ≤ weight splitWeights lighter := by
    apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro i mem _
    simp only [lighter,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  have h := opt.2.2 _ (Finset.subset_univ _) tree
  have exactCosts := split_weights
  omega

end CLRS.SpanningTrees.WorkedExamples
