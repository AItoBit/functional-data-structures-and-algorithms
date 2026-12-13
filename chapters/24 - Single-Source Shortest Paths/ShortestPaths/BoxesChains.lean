import ShortestPaths.Boxes
import ShortestPaths.DAGChains
import Mathlib.Data.List.Chain

namespace CLRS.ShortestPaths.Boxes

structure Prepared where
  input : List ℤ
  coordinates : List ℤ
  mass : ℤ
  deriving Repr

def prepareOne (input : List ℤ) : Prepared :=
  let sorted := canonical input
  ⟨input, sorted, sorted.sum⟩

def prepare (xs : List (List ℤ)) : List Prepared :=
  (xs.map prepareOne).mergeSort (fun a b => decide (a.mass ≤ b.mass))

theorem prepare_perm (xs : List (List ℤ)) : (prepare xs).Perm (xs.map prepareOne) :=
  List.mergeSort_perm _ _

theorem prepared_spec {xs : List (List ℤ)} {b : Prepared} (h : b ∈ prepare xs) :
    b.input ∈ xs ∧ b.coordinates = canonical b.input ∧ b.mass = b.coordinates.sum := by
  obtain ⟨x,hx,it⟩ := List.mem_map.mp ((prepare_perm xs).mem_iff.mp h)
  rw [← it]
  exact ⟨hx,rfl,rfl⟩

theorem prepare_ordered (xs : List (List ℤ)) :
    (prepare xs).Pairwise (fun a b => a.mass ≤ b.mass) := by
  let r : Prepared → Prepared → Prop := fun a b => a.mass ≤ b.mass
  letI : IsTotal Prepared r := ⟨fun a b => le_total a.mass b.mass⟩
  letI : IsTrans Prepared r := ⟨fun a b c ab bc => Int.le_trans ab bc⟩
  exact List.sorted_mergeSort' r (xs.map prepareOne)

theorem sum_le_of_matching {a b : List ℤ} (h : List.Forall₂ (· < ·) a b) :
    a.sum ≤ b.sum := by
  induction h with
  | nil => exact Int.le_refl _
  | @cons x y a b lt rest ih =>
    simp only [List.sum_cons]
    omega

theorem sum_lt_of_matching {a b : List ℤ} (h : List.Forall₂ (· < ·) a b) (ne : a ≠ []) :
    a.sum < b.sum := by
  cases h with
  | nil => contradiction
  | @cons x y a b lt rest =>
    have le := sum_le_of_matching rest
    simp only [List.sum_cons]
    omega

/-- Precompute canonical forms and order by their dimension sums. Then
each ordered pair uses a coordinate scan. Empty boxes are excluded from
the edge relation, since the problem uses positive dimensions. -/
def vector (bs : List Prepared) : Vector Prepared bs.length := ⟨bs.toArray,by simp⟩

theorem vector_get (bs : List Prepared) (i : Fin bs.length) : (vector bs).get i = bs.get i := by
  simp [vector,Vector.get]

def graph (bs : List Prepared) : DAGChains.Adj bs.length :=
  let table := vector bs
  fun i => (List.finRange bs.length).filter fun j =>
    !(table.get i).coordinates.isEmpty && compareSorted (table.get i).coordinates (table.get j).coordinates

theorem graph_forward {bs : List Prepared}
    (ordered : bs.Pairwise (fun a b => a.mass ≤ b.mass))
    (spec : ∀ b ∈ bs, b.mass = b.coordinates.sum) :
    ∀ i j, j ∈ graph bs i → i < j := by
  intro i j h
  have hh : (!((bs.get i).coordinates.isEmpty) &&
      compareSorted (bs.get i).coordinates (bs.get j).coordinates) = true := by
    simpa only [graph,List.mem_filter,List.mem_finRange,true_and,vector_get] using h
  obtain ⟨dim, comp⟩ := Bool.and_eq_true_iff.mp hh
  have dims : (bs.get i).coordinates ≠ [] := by
    intro e
    rw [e] at dim
    contradiction
  have lt := sum_lt_of_matching ((compareSorted_spec _ _).mp comp) dims
  have ma := spec (bs.get i) (List.get_mem _ _)
  have mb := spec (bs.get j) (List.get_mem _ _)
  rw [← ma,← mb] at lt
  by_contra! hji
  rcases lt_or_eq_of_le hji with strictly | eq
  · exact (not_lt_of_ge (List.Sorted.rel_get_of_lt ordered strictly)) lt
  · subst j
    exact (lt_irrefl _ lt)

theorem prepared_graph_spec (xs : List (List ℤ)) (i j : Fin (prepare xs).length)
    (nonempty : ∀ x ∈ xs, x ≠ []) :
    j ∈ graph (prepare xs) i ↔ Nests ((prepare xs).get i).input ((prepare xs).get j).input := by
  obtain ⟨mi,ni,_⟩ := prepared_spec (List.get_mem _ i)
  obtain ⟨mj,nj,_⟩ := prepared_spec (List.get_mem _ j)
  have ne : ((prepare xs).get i).coordinates ≠ [] := by
    rw [ni]
    intro e
    have := (canonical_perm ((prepare xs).get i).input).length_eq
    rw [e] at this
    exact nonempty _ mi (List.length_eq_zero_iff.mp this.symm)
  have ne' : canonical ((prepare xs).get i).input ≠ [] := ni ▸ ne
  simp only [graph,List.mem_filter,List.mem_finRange,true_and,vector_get,Bool.and_eq_true_iff,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ni,nj,ne', not_false_eq_true, true_and,
    compareSorted_spec,nests_iff_canonical]
  exact ⟨And.right,fun h => ⟨ne',h⟩⟩

def longestBoxes (xs : List (List ℤ)) : List (List ℤ) :=
  let bs := prepare xs
  (DAGChains.longest (graph bs)).1.map fun i => (bs.get i).input

def AnswerValid (xs : List (List ℤ)) (answer : List (List ℤ)) : Prop :=
  (∀ a ∈ answer, a ∈ xs) ∧ List.Chain' Nests answer

theorem chain_nests (xs : List (List ℤ)) (nonempty : ∀ x ∈ xs, x ≠ [])
    {i : Fin (prepare xs).length} {is : List (Fin (prepare xs).length)}
    (p : DAGChains.Chain (graph (prepare xs)) i is) :
    List.Chain' Nests ((i::is).map fun i => ((prepare xs).get i).input) := by
  induction p with
  | stop => exact List.chain'_singleton _
  | @next i j js edge tail ih =>
    have nest := (prepared_graph_spec xs i j nonempty).mp edge
    change List.Chain' Nests (((prepare xs).get i).input :: ((prepare xs).get j).input ::
      (js.map fun j => ((prepare xs).get j).input))
    exact List.chain'_cons.mpr ⟨nest,ih⟩

theorem longestBoxes_valid (xs : List (List ℤ)) (nonempty : ∀ x ∈ xs, x ≠ []) :
    AnswerValid xs (longestBoxes xs) := by
  unfold longestBoxes
  constructor
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (prepared_spec (List.get_mem _ i)).1
  · have fwd := graph_forward (prepare_ordered xs) (fun _ m => (prepared_spec m).2.2)
    rcases (DAGChains.longest_correct (graph (prepare xs)) fwd).2.1 with h | ⟨i,is,h,p⟩
    · simpa [h] using (List.chain'_nil (R:=Nests) : List.Chain' Nests ([] : List (List ℤ)))
    · change List.Chain' Nests ((DAGChains.longest (graph (prepare xs))).1.map
        fun j => ((prepare xs).get j).input)
      rw [h]
      exact chain_nests xs nonempty p

theorem longestBoxes_optimal (xs : List (List ℤ)) (nonempty : ∀ x ∈ xs, x ≠ [])
    (i : Fin (prepare xs).length) (is : List (Fin (prepare xs).length))
    (h : List.Chain' Nests ((i::is).map fun j => ((prepare xs).get j).input)) :
    is.length+1 ≤ (longestBoxes xs).length := by
  have construct (i : Fin (prepare xs).length) (is : List (Fin (prepare xs).length))
      (hs : List.Chain' Nests ((i::is).map fun j => ((prepare xs).get j).input)) :
      DAGChains.Chain (graph (prepare xs)) i is := by
    induction is generalizing i with
    | nil => exact .stop
    | cons j js ih =>
      change List.Chain' Nests (((prepare xs).get i).input :: ((prepare xs).get j).input ::
        (js.map fun j => ((prepare xs).get j).input)) at hs
      rw [List.chain'_cons] at hs
      exact .next ((prepared_graph_spec xs i j nonempty).mpr hs.1) (ih j hs.2)
  have fwd := graph_forward (prepare_ordered xs) (fun _ m => (prepared_spec m).2.2)
  have opt := DAGChains.longest_correct (graph (prepare xs)) fwd
  unfold longestBoxes
  rw [List.length_map,← opt.1]
  exact opt.2.2 i is (construct i is h)

end CLRS.ShortestPaths.Boxes
