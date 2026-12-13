import ShortestPaths.DijkstraTree
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.ShortestPaths.Dijkstra.Subdivision

inductive Vertex (n : ℕ)
  | original : Fin n → Vertex n
  | interior : Fin n → ℕ → ℕ → Vertex n
  deriving DecidableEq, Repr

open Vertex

/-- An interior vertex is keyed by the original edge's source and row
index, along with the number of unit arcs still needed. This keeps
parallel edges separate. -/
inductive Arc (g : Adj n) : Vertex n → Vertex n → Prop
  | unit {u v : Fin n} {i : ℕ} : (g u)[i]? = some (v,(1 : ℤ)) → Arc g (.original u) (.original v)
  | enter {u v : Fin n} {i : ℕ} {w : ℤ} : (g u)[i]? = some (v,w) → 1 < w →
      Arc g (.original u) (.interior u i (w.toNat-1))
  | advance {u : Fin n} {i k : ℕ} : Arc g (.interior u i (k+2)) (.interior u i (k+1))
  | leave {u v : Fin n} {i : ℕ} {w : ℤ} : (g u)[i]? = some (v,w) → Arc g (.interior u i 1) (.original v)

inductive Steps (g : Adj n) (start : Vertex n) : Vertex n → ℕ → Prop
  | nil : Steps g start start 0
  | snoc : Steps g start u k → Arc g u v → Steps g start v (k+1)

theorem Steps.append {g : Adj n} {u v z : Vertex n} {m k : ℕ}
    (p : Steps g u v m) (q : Steps g v z k) : Steps g u z (m+k) := by
  induction q with
  | nil => simpa using p
  | snoc pr e ih => simpa [Nat.add_assoc] using ih.snoc e

theorem interior_finish {g : Adj n} {u v : Fin n} {i : ℕ} {w : ℤ}
    (edge : (g u)[i]? = some (v,w)) (k : ℕ) :
    Steps g (.interior u i (k+1)) (.original v) (k+1) := by
  induction k with
  | zero => exact Steps.nil.snoc (.leave edge)
  | succ k ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Steps.nil.snoc (Arc.advance (g:=g) (u:=u) (i:=i) (k:=k))).append ih

theorem expand_edge {g : Adj n} {u v : Fin n} {w : ℤ}
    (edge : (v,w) ∈ g u) (pos : 0 < w) :
    Steps g (.original u) (.original v) w.toNat := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp edge
  by_cases one : w = 1
  · subst w
    exact Steps.nil.snoc (.unit hi)
  · have two : 1 < w := by omega
    let k := w.toNat-2
    have eq1 : w.toNat-1 = k+1 := by dsimp [k]; omega
    have eq2 : w.toNat = 1+(k+1) := by dsimp [k]; omega
    have first : Steps g (.original u) (.interior u i (w.toNat-1)) 1 :=
      Steps.nil.snoc (.enter hi two)
    rw [eq1] at first
    rw [eq2]
    exact first.append (interior_finish hi k)

theorem expand_walk {g : Adj n} {s v : Fin n} {c : ℤ}
    (positive : ∀ x y w, (y,w) ∈ g x → 0 < w) (walk : Walk g s v c) :
    Steps g (.original s) (.original v) c.toNat := by
  induction walk with
  | start => exact .nil
  | @step u v c w prev edge ih =>
    have wp := positive u v w edge
    have cn := walk_nonneg (fun x y w h => (positive x y w h).le) prev
    have eq : (c+w).toNat = c.toNat+w.toNat := Int.toNat_add cn wp.le
    rw [eq]
    exact ih.append (expand_edge edge wp)

private def CompressInvariant (g : Adj n) (s : Fin n) (v : Vertex n) (k : ℕ) : Prop :=
  match v with
  | .original u => Walk g s u (k : ℤ)
  | .interior u i left =>
      ∃ (c w : ℤ) (y : Fin n),
        Walk g s u c ∧ (g u)[i]? = some (y,w) ∧
        0 < left ∧ (left : ℤ) < w ∧ (k : ℤ) + (left : ℤ) = c+w

theorem compress_invariant {g : Adj n} {s : Fin n} {v : Vertex n} {k : ℕ}
    (p : Steps g (.original s) v k) : CompressInvariant g s v k := by
  induction p with
  | nil => exact .start
  | @snoc u k v _ e ih =>
    cases e with
    | unit h =>
      change Walk g s _ (↑(k+1))
      rw [Int.natCast_succ]
      exact Walk.step ih (List.mem_iff_getElem?.mpr ⟨_,h⟩)
    | @enter u v i w h pos =>
      unfold CompressInvariant
      exact ⟨(k : ℤ),w,v,ih,h,by omega,by omega,by omega⟩
    | @advance u i r =>
      obtain ⟨c,w,y,walk,e,_,bound,eq⟩ := ih
      exact ⟨c,w,y,walk,e,by omega,by omega,by omega⟩
    | @leave u v i w h =>
      obtain ⟨c,w',y,walk,e,_,_,eq⟩ := ih
      rw [h] at e
      simp only [Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      change Walk g s v (↑(k+1))
      have hc : (↑(k+1) : ℤ) = c+w := by omega
      rw [hc]
      exact Walk.step walk (List.mem_iff_getElem?.mpr ⟨_,h⟩)

theorem subdivision_exact {g : Adj n} {s v : Fin n} {d : ℕ}
    (positive : ∀ x y w, (y,w) ∈ g x → 0 < w) :
    Steps g (.original s) (.original v) d ↔ Walk g s v (d : ℤ) :=
  ⟨compress_invariant, fun h => by simpa using expand_walk positive h⟩

private def extraVertices (g : Adj n) (u : Fin n) : List (Vertex n) :=
  ((g u).zipIdx).flatMap fun (edge,i) =>
    (List.range (edge.2.toNat-1)).map fun left => .interior u i (left+1)

/-- The positive-weight expansion creates one disjoint chain per edge. -/
def vertexEnumeration (g : Adj n) : List (Vertex n) :=
  ((List.finRange n).map (.original ·)) ++ (List.finRange n).flatMap (extraVertices g)

theorem vertex_count (g : Adj n) :
    (vertexEnumeration g).length =
      n + ((List.finRange n).map fun u => ((g u).map fun e => e.2.toNat-1).sum).sum := by
  have work (xs : List (Fin n × ℤ)) (u : Fin n) (i : ℕ) :
      ((xs.zipIdx i).flatMap fun (edge,j) =>
        (List.range (edge.2.toNat-1)).map fun left => Vertex.interior u j (left+1)).length =
        (xs.map fun e => e.2.toNat-1).sum := by
    induction xs generalizing i with
    | nil => simp
    | cons e es ih => simp [List.zipIdx_cons,List.length_flatMap,ih]
  have sums (rows : List (Fin n)) :
      (rows.flatMap (extraVertices g)).length =
        (rows.map fun u => ((g u).map fun e => e.2.toNat-1).sum).sum := by
    induction rows with
    | nil => rfl
    | cons u us ih => simp only [List.flatMap_cons,List.length_append,extraVertices,List.map_cons,List.sum_cons,ih,work]
  rw [vertexEnumeration,List.length_append,List.length_map,List.length_finRange,sums]

end CLRS.ShortestPaths.Dijkstra.Subdivision
