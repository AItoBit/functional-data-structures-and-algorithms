import GraphAlgorithms.Representation

namespace CLRS.GraphAlgorithms.Representation

def pushSlot (a : Vector (List (Fin n)) n) (u v : Fin n) : Vector (List (Fin n)) n :=
  a.set u (v :: a.get u) u.isLt

def transposeVector (a : Adj n) : Vector (List (Fin n)) n :=
  (edges a).foldl (fun out (u,v) => pushSlot out v u) (Vector.replicate n [])

theorem push_slot (a : Vector (List (Fin n)) n) (u v : Fin n) :
    (pushSlot a u v).get = push a.get u v := by
  funext i
  simp only [pushSlot,Vector.get,push,Vector.getElem_set]
  by_cases h : i = u
  · simp [h]
  · have ne : i.val ≠ u.val := fun e => h (Fin.ext e)
    simp [h,ne,Ne.symm ne]

theorem vector_transpose (a : Adj n) : (transposeVector a).get = transposeAdj a := by
  have rep (es : List (Fin n × Fin n)) (v : Vector (List (Fin n)) n) :
      (es.foldl (fun out (u,w) => pushSlot out w u) v).get =
        es.foldl (fun out (u,w) => push out w u) v.get := by
    induction es generalizing v with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u,w⟩ := e
      simp only [List.foldl_cons,ih,push_slot]
  unfold transposeVector transposeAdj
  rw [rep]
  congr 1
  funext u
  simp [Vector.get]

def bumpSlot (a : Vector ℕ n) (u : Fin n) : Vector ℕ n :=
  a.set u (a.get u + 1) u.isLt

def inDegreesVector (a : Adj n) : Vector ℕ n :=
  (edges a).foldl (fun out (_,v) => bumpSlot out v) (Vector.replicate n 0)

theorem bump_slot (a : Vector ℕ n) (u : Fin n) :
    (bumpSlot a u).get = bump a.get u := by
  funext i
  simp only [bumpSlot,Vector.get,bump,Vector.getElem_set]
  by_cases h : i = u
  · simp [h]
  · have ne : i.val ≠ u.val := fun e => h (Fin.ext e)
    simp [h,ne,Ne.symm ne]

theorem vector_indegrees (a : Adj n) (u : Fin n) : (inDegreesVector a).get u = indegree a u := by
  have ref (es : List (Fin n × Fin n)) (v : Vector ℕ n) :
      (es.foldl (fun out (_,w) => bumpSlot out w) v).get =
        es.foldl (fun out (_,w) => bump out w) v.get := by
    induction es generalizing v with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨x,w⟩ := e
      simp only [List.foldl_cons,ih,bump_slot]
  rw [← indegrees_exact a u]
  unfold inDegreesVector inDegrees
  rw [ref]
  simp [fold_indegree,Vector.get,indegree]

end CLRS.GraphAlgorithms.Representation
