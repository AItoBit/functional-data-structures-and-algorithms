import GraphAlgorithms.Representation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic

namespace CLRS.GraphAlgorithms.Representation

def incidence (e : Fin n × Fin n) (v : Fin n) : ℤ :=
  if e.1 = v then 1 else if e.2 = v then -1 else 0

def incidenceGram (g : Adj n) (u v : Fin n) : ℤ :=
  ((edges g).map fun e => incidence e u * incidence e v).sum

def endpointMultiplicity (es : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (es.filter fun e => e.1 == v).length + (es.filter fun e => e.2 == v).length

def arcMultiplicity (es : List (Fin n × Fin n)) (u v : Fin n) : ℕ :=
  (es.filter fun e => decide (e.1 = u ∧ e.2 = v)).length

theorem gram_diagonal (es : List (Fin n × Fin n)) (v : Fin n)
    (loops : ∀ e ∈ es, e.1 ≠ e.2) :
    (es.map fun e => incidence e v * incidence e v).sum = (endpointMultiplicity es v : ℤ) := by
  induction es with
  | nil => simp [endpointMultiplicity]
  | cons e es ih =>
    have tail := ih (fun p h => loops p (by simp [h]))
    have ne := loops e (by simp)
    obtain ⟨x,y⟩ := e
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact (ne (hx.trans hy.symm)).elim
    · simp [endpointMultiplicity,incidence,hx,hy,beq_iff_eq] at tail ⊢
      omega
    · simp [endpointMultiplicity,incidence,hx,hy,beq_iff_eq] at tail ⊢
      omega
    · simpa [endpointMultiplicity,incidence,hx,hy,beq_iff_eq] using tail

theorem gram_off_diagonal (es : List (Fin n × Fin n)) (u v : Fin n) (ne : u ≠ v) :
    (es.map fun e => incidence e u * incidence e v).sum =
      -((arcMultiplicity es u v + arcMultiplicity es v u : ℕ) : ℤ) := by
  induction es with
  | nil => simp [arcMultiplicity]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases a : x = u <;> by_cases b : x = v <;>
      by_cases c : y = u <;> by_cases d : y = v <;>
      first
      | exact (ne (a.symm.trans b)).elim
      | exact (ne (c.symm.trans d)).elim
      | simp [arcMultiplicity,incidence,a,b,c,d,ne,Ne.symm ne,beq_iff_eq,Prod.mk.injEq] at ih ⊢
        omega

/-- Keep each neighbor the first time its stamp is encountered. The
stamp vector is shared across rows in the indexed implementation. -/
def distinctNeighbors (row : ℕ) (seen : Fin n → ℕ) :
    List (Fin n) → List (Fin n)
  | [] => []
  | v::vs =>
    if seen v = row then distinctNeighbors row seen vs
    else v :: distinctNeighbors row (fun w => if w = v then row else seen w) vs

theorem distinct_mem (row : ℕ) (seen : Fin n → ℕ) (xs : List (Fin n)) (v : Fin n) :
    v ∈ distinctNeighbors row seen xs ↔ v ∈ xs ∧ seen v ≠ row := by
  induction xs generalizing seen with
  | nil => simp [distinctNeighbors]
  | cons x xs ih =>
    by_cases mark : seen x = row
    · rw [distinctNeighbors,if_pos mark,ih]
      by_cases eq : v = x
      · subst v
        simp [mark]
      · simp [eq]
    · by_cases eq : v = x
      · simp [distinctNeighbors,mark,eq]
      · simp [distinctNeighbors,mark,eq,ih]

theorem distinct_nodup (row : ℕ) (seen : Fin n → ℕ) (xs : List (Fin n)) :
    (distinctNeighbors row seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [distinctNeighbors]
  | cons x xs ih =>
    by_cases mark : seen x = row
    · simpa [distinctNeighbors,mark] using ih seen
    · simp [distinctNeighbors,mark,distinct_mem,ih]

def simplifyUndirected (a : Adj n) : Adj n :=
  let rev := transposeAdj a
  fun u => distinctNeighbors 1 (fun v => if v = u then 1 else 0) (a u ++ rev u)

theorem simplify_edges (a : Adj n) (u v : Fin n) :
    v ∈ simplifyUndirected a u ↔ (v ∈ a u ∨ u ∈ a v) ∧ v ≠ u := by
  by_cases h : v = u <;> simp [simplifyUndirected,distinct_mem,transpose_correct,h]

end CLRS.GraphAlgorithms.Representation
