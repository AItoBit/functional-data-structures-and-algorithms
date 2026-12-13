import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sort

/-! Executable component labels, sorted edge scans, and a cut-based reference
implementation of Prim. Edges have identities, so the data model can also
represent parallel edges. -/
namespace CLRS.SpanningTrees

section Order
variable {E : Type*}

def sortedEdges (w : E → ℤ) (edges : List E) : List E :=
  edges.mergeSort (fun a b => decide (w a ≤ w b))

theorem sortedEdges_perm (w : E → ℤ) (edges : List E) :
    (sortedEdges w edges).Perm edges := List.mergeSort_perm _ _

theorem sortedEdges_sorted (w : E → ℤ) (edges : List E) :
    (sortedEdges w edges).Pairwise (fun a b => w a ≤ w b) := by
  let r : E → E → Prop := fun a b => w a ≤ w b
  letI : IsTotal E r := ⟨fun a b => le_total (w a) (w b)⟩
  letI : IsTrans E r := ⟨fun a b c hab hbc => Int.le_trans hab hbc⟩
  exact List.sorted_mergeSort' (r := r) edges

end Order

def mergeLabels {V : Type*} [DecidableEq V] (f : V → V) (x y : V) : V → V :=
  fun z => if f z = f x then f y else f z

theorem mergeLabels_eq {V : Type*} [DecidableEq V] (f : V → V) (x y a b : V) :
    mergeLabels f x y a = mergeLabels f x y b ↔
      f a = f b ∨ (f a = f x ∧ f b = f y) ∨ (f a = f y ∧ f b = f x) := by
  by_cases ha : f a = f x <;> by_cases hb : f b = f x
  · simp [mergeLabels, ha, hb]
  · have hh : f x ≠ f b := Ne.symm hb
    simp [mergeLabels, ha, hb, hh, eq_comm (a := f y)]
  · simp [mergeLabels, ha, hb]
  · simp [mergeLabels, ha, hb]

section Kruskal
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

structure KruskalState (V E : Type*) where
  labels : V → V
  selected : Finset E

def KruskalState.start : KruskalState V E := ⟨id, ∅⟩

def kruskalStep (ends : E → V × V) (s : KruskalState V E) (e : E) :
    KruskalState V E :=
  let (x,y) := ends e
  if s.labels x = s.labels y then s
  else ⟨mergeLabels s.labels x y, insert e s.selected⟩

def kruskalScan (ends : E → V × V) (edges : List E) (s : KruskalState V E) :
    KruskalState V E :=
  edges.foldl (kruskalStep ends) s

def kruskal (ends : E → V × V) (w : E → ℤ) (edges : List E) : Finset E :=
  (kruskalScan ends (sortedEdges w edges) KruskalState.start).selected

end Kruskal

section Prim
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def crossing (ends : E → V × V) (seen : Finset V) (e : E) : Bool :=
  decide (((ends e).1 ∈ seen) ≠ ((ends e).2 ∈ seen))

def outside (ends : E → V × V) (seen : Finset V) (e : E) : V :=
  if (ends e).1 ∈ seen then (ends e).2 else (ends e).1

omit [DecidableEq E] in
theorem outside_fresh (ends : E → V × V) (seen : Finset V) {e : E}
    (h : crossing ends seen e = true) : outside ends seen e ∉ seen := by
  have he := of_decide_eq_true h
  unfold outside
  by_cases hs : (ends e).1 ∈ seen
  · rw [if_pos hs]
    intro ht
    exact he (propext (iff_of_true hs ht))
  · simpa only [if_neg hs] using hs

omit [DecidableEq E] in
theorem outside_decreasing [Fintype V] (ends : E → V × V) (seen : Finset V) {e : E}
    (h : crossing ends seen e = true) :
    (Finset.univ \ insert (outside ends seen e) seen).card < (Finset.univ \ seen).card := by
  apply Finset.card_lt_card
  have hf := outside_fresh ends seen h
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hx ⊢
    exact hx.2
  · intro eq
    have hg : outside ends seen e ∈ Finset.univ \ seen := by simp [hf]
    rw [← eq] at hg
    simp at hg

def primRun [Fintype V] (ends : E → V × V) (edges : List E) (seen : Finset V) (chosen : Finset E) :
    Finset V × Finset E :=
  match _h : edges.find? (crossing ends seen) with
  | none => (seen,chosen)
  | some e => primRun ends edges (insert (outside ends seen e) seen) (insert e chosen)
termination_by (Finset.univ \ seen).card
decreasing_by exact outside_decreasing _ _ (List.find?_eq_some_iff_append.mp _h).1

def prim [Fintype V] (ends : E → V × V) (w : E → ℤ) (edges : List E) (root : V) : Finset E :=
  (primRun ends (sortedEdges w edges) {root} ∅).2

end Prim
end CLRS.SpanningTrees
