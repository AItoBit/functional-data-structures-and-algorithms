import GraphAlgorithms.SCCKosaraju
import Init.Data.Vector.Lemmas

namespace CLRS.GraphAlgorithms.SCC

open DFS Topo

def addReverse (v : Fin n) (table : Vector (List (Fin n)) n) :
    List (Fin n) → Vector (List (Fin n)) n
  | [] => table
  | u::us => addReverse v (table.set u.val (v :: table[u.val])) us

theorem addReverse_get (v z : Fin n) (table : Vector (List (Fin n)) n)
    (xs : List (Fin n)) (unique : xs.Nodup) :
    (addReverse v table xs)[z.val] = if z ∈ xs then v :: table[z.val] else table[z.val] := by
  induction xs generalizing table with
  | nil => simp [addReverse]
  | cons u us ih =>
    rw [addReverse, ih _ (List.nodup_cons.mp unique).2,Vector.getElem_set]
    by_cases h : z = u
    · subst u
      have ne := (List.nodup_cons.mp unique).1
      simp [ne]
    · have h' : u.val ≠ z.val := fun e => h (Fin.ext e.symm)
      simp [h,h']

def transposeRows (adj : Fin n → List (Fin n)) (vertices : List (Fin n)) :
    Vector (List (Fin n)) n :=
  vertices.foldr (fun v tbl => addReverse v tbl (adj v)) (Vector.replicate n [])

theorem transposeRows_get (adj : Fin n → List (Fin n)) (vertices : List (Fin n))
    (unique : ∀ x, (adj x).Nodup) (z : Fin n) :
    (transposeRows adj vertices)[z.val] = vertices.filter fun v => decide (z ∈ adj v) := by
  induction vertices with
  | nil => simp [transposeRows]
  | cons v vs ih =>
    change (addReverse v (transposeRows adj vs) (adj v))[z.val] = _
    rw [addReverse_get _ _ _ _ (unique v),ih]
    by_cases h : z ∈ adj v <;> simp [h]

/-- Transpose in one indexed write per edge, initialized with one empty
bucket per vertex. Reading a bucket is one indexed access. -/
def transposeIndexed (adj : Fin n → List (Fin n)) : Fin n → List (Fin n) :=
  let rows := transposeRows adj (List.finRange n)
  fun z => rows[z.val]

theorem transposeIndexed_eq (adj : Fin n → List (Fin n)) (unique : ∀ x, (adj x).Nodup) :
    transposeIndexed adj = transposeAdj adj := by
  funext z
  exact transposeRows_get adj (List.finRange n) unique z

def transposeCharge (adj : Fin n → List (Fin n)) : ℕ :=
  n+((List.finRange n).map fun v => (adj v).length).sum

theorem transposeCharge_exact (adj : Fin n → List (Fin n)) :
    transposeCharge adj = n+((List.finRange n).flatMap adj).length := by
  simp [transposeCharge,List.length_flatMap]

def kosarajuIndexed (adj : Fin n → List (Fin n)) (order : List (Fin n)) : List (List (Fin n)) :=
  (forest (transposeIndexed adj) (revPost (forest adj order))).map Tree.preorder

theorem kosarajuIndexed_exact (adj : Fin n → List (Fin n)) (order : List (Fin n))
    (all : ∀ a, a ∈ order) (unique : ∀ x, (adj x).Nodup) :
    (∀ c ∈ kosarajuIndexed adj order, IsComponent (ofAdj adj) c) ∧
      ∀ a, ∃ c ∈ kosarajuIndexed adj order, a ∈ c := by
  simpa only [kosarajuIndexed,transposeIndexed_eq adj unique] using kosaraju_exact adj order all

end CLRS.GraphAlgorithms.SCC
