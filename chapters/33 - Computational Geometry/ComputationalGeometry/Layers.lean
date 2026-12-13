import ComputationalGeometry.GrahamCost
import ComputationalGeometry.GrahamTurns
import Mathlib.Tactic.Linarith

namespace CLRS.ComputationalGeometry

variable {α : Type} [DecidableEq α]

def removeLayer (layer remaining : List α) : List α :=
  remaining.filter fun p => !layer.contains p

theorem mem_removeLayer (layer remaining : List α) (p : α) :
    p ∈ removeLayer layer remaining ↔ p ∈ remaining ∧ p ∉ layer := by
  simp [removeLayer]

theorem removeLayer_decreases {layer remaining : List α}
    (progress : ∃ p ∈ remaining, p ∈ layer) :
    (removeLayer layer remaining).length < remaining.length := by
  obtain ⟨p,hp,hl⟩ := progress
  have sub : (removeLayer layer remaining).Sublist remaining := List.filter_sublist
  apply lt_of_le_of_ne sub.length_le
  intro le
  have eq := sub.eq_of_length le
  have b : p ∈ removeLayer layer remaining := eq.symm ▸ hp
  exact ((mem_removeLayer _ _ _).mp b).2 hl

/-- Each layer is a subset of the remaining list and selects at least one entry
as long as any point remains. -/
def LayerSelector (select : List α → List α) : Prop :=
  (∀ l, select l ⊆ l) ∧ (∀ l, l ≠ [] → select l ≠ [])

def peel (select : List α → List α) : ℕ → List α → List (List α)
  | 0, _ => []
  | k+1, l =>
    if l.isEmpty then [] else
      let layer := select l
      layer :: peel select k (removeLayer layer l)

def layers (select : List α → List α) (l : List α) : List (List α) :=
  peel select l.length l

theorem peel_partition (select : List α → List α) (ok : LayerSelector select)
    (k : ℕ) (l : List α) (bound : l.length ≤ k) (p : α) :
    p ∈ (peel select k l).flatten ↔ p ∈ l := by
  induction k generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e,peel]
  | succ k ih =>
    cases l with
    | nil => simp [peel]
    | cons x xs =>
      let l := x::xs
      have h := ok.2 l (by simp [l])
      have progress : ∃ p ∈ l, p ∈ select l := by
        cases e : select l with
        | nil => exact (h e).elim
        | cons z zs =>
          have hz : z ∈ select l := by simp [e]
          exact ⟨z,ok.1 l hz,by simp⟩
      have short := removeLayer_decreases progress
      have b : (removeLayer (select l) l).length ≤ k := by
        change l.length ≤ k+1 at bound
        omega
      change p ∈ (peel select (k+1) l).flatten ↔ p ∈ l
      simp only [peel,show l.isEmpty = false from rfl,Bool.false_eq_true,if_false,List.flatten_cons,List.mem_append]
      rw [ih _ b,mem_removeLayer]
      exact ⟨fun h => h.elim (fun h => ok.1 l h) And.left,
        fun h => if hp : p ∈ select l then Or.inl hp else Or.inr ⟨h,hp⟩⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem graham_selector : LayerSelector (Graham.run : List (Point K) → List (Point K)) := by
  refine ⟨Graham.run_subset,?_⟩
  intro l ne
  have perm := Graham.sortBy_perm Graham.bottomKey l
  unfold Graham.run
  split
  · rename_i h
    rw [h] at perm
    intro _
    exact ne (List.Perm.nil_eq perm).symm
  · simp [Graham.scanSorted]

def convexLayers (points : List (Point K)) : List (List (Point K)) := layers Graham.run points

theorem convexLayers_partition (points : List (Point K)) (p : Point K) :
    p ∈ (convexLayers points).flatten ↔ p ∈ points :=
  peel_partition _ graham_selector _ _ le_rfl _

theorem convexLayers_first (points : List (Point K)) (h : points ≠ []) (p : Point K) :
    p ∈ (convexLayers points).headD [] ↔ p ∈ (Graham.hull points).extremePoints K := by
  cases points with
  | nil => contradiction
  | cons a t =>
    simpa [convexLayers,layers,peel] using Graham.run_vertices (a::t) p

def Dominates (p q : Point K) : Prop := q.1 ≤ p.1 ∧ q.2 ≤ p.2
instance (p q : Point K) : Decidable (Dominates p q) :=
  inferInstanceAs (Decidable (q.1 ≤ p.1 ∧ q.2 ≤ p.2))

def maximal (points : List (Point K)) : List (Point K) :=
  points.filter fun p => !(points.any fun q => decide (q ≠ p ∧ Dominates q p))

theorem maximal_spec (points : List (Point K)) (p : Point K) :
    p ∈ maximal points ↔ p ∈ points ∧ ∀ q ∈ points, Dominates q p → q = p := by
  simp [maximal,not_and_or]
  intro hp
  constructor
  · intro h a b mem dom
    by_contra ne
    exact h a b mem ne dom
  · intro h a b mem ne dom
    exact ne (h a b mem dom)

theorem dominates_score {p q : Point K} (h : Dominates q p) (ne : q ≠ p) :
    p.1+p.2 < q.1+q.2 := by
  rcases h with ⟨hx,hy⟩
  by_contra! h
  apply ne
  apply Prod.ext
  · linarith
  · linarith

theorem maximal_selector : LayerSelector (maximal : List (Point K) → List (Point K)) := by
  constructor
  · intro l p hp
    exact (maximal_spec l p).mp hp |>.1
  · intro l nonempty
    let sorted := Graham.sortBy (fun p : Point K => -(p.1+p.2)) l
    have perm : sorted.Perm l := Graham.sortBy_perm _ _
    have order := Graham.sortBy_sorted (fun p : Point K => -(p.1+p.2)) l
    cases e : sorted with
    | nil =>
      rw [e] at perm
      exact (nonempty (List.Perm.nil_eq perm).symm).elim
    | cons p rest =>
      rw [e] at perm
      change sorted.Pairwise _ at order
      rw [e] at order
      have mp : p ∈ maximal l := by
        refine (maximal_spec l p).mpr ⟨perm.mem_iff.mp (by simp),?_⟩
        intro q hq dom
        by_contra ne
        rcases List.mem_cons.mp (perm.mem_iff.mpr hq) with rfl | inside
        · exact ne rfl
        · have cmp := (List.pairwise_cons.mp order).1 q inside
          exact (not_le_of_gt (dominates_score dom ne)) (by linarith)
      intro z
      simp [z] at mp

def maximalLayers (points : List (Point K)) : List (List (Point K)) := layers maximal points

theorem maximalLayers_partition (points : List (Point K)) (p : Point K) :
    p ∈ (maximalLayers points).flatten ↔ p ∈ points :=
  peel_partition _ maximal_selector _ _ le_rfl _

end CLRS.ComputationalGeometry
