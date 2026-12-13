import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

namespace CLRS.GraphAlgorithms.Representation

abbrev Adj (n : ℕ) := Fin n → List (Fin n)
abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

def matrix (a : Adj n) : Matrix n := fun u v => decide (v ∈ a u)
def adjacency (m : Matrix n) : Adj n := fun u => (List.finRange n).filter (m u)

@[simp] theorem adjacency_mem (m : Matrix n) (u v : Fin n) :
    v ∈ adjacency m u ↔ m u v = true := by simp [adjacency]

theorem matrix_adjacency (m : Matrix n) : matrix (adjacency m) = m := by
  funext u v
  simp [matrix]

def edges (g : Adj n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (g u).map fun v => (u,v)

theorem edges_mem (g : Adj n) (u v : Fin n) : (u,v) ∈ edges g ↔ v ∈ g u := by
  simp [edges]

def outDegrees (g : Adj n) : List ℕ := (List.finRange n).map fun u => (g u).length

def indegree (g : Adj n) (v : Fin n) : ℕ :=
  ((edges g).filter fun e => e.2 == v).length

def bump (a : Fin n → ℕ) (u : Fin n) : Fin n → ℕ :=
  fun i => if i = u then a i + 1 else a i

def inDegrees (g : Adj n) : Fin n → ℕ :=
  (edges g).foldl (fun a e => bump a e.2) (fun _ => 0)

theorem fold_indegree (es : List (Fin n × Fin n)) (a : Fin n → ℕ) (v : Fin n) :
    es.foldl (fun a e => bump a e.2) a v = a v + (es.filter fun e => e.2 == v).length := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    by_cases h : e.2 = v
    · simp [List.foldl_cons,ih,bump,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp [List.foldl_cons,ih,bump,h,Ne.symm h]

theorem indegrees_exact (g : Adj n) (v : Fin n) :
    inDegrees g v = indegree g v := by simp [inDegrees,indegree,fold_indegree]

def push (a : Adj n) (u v : Fin n) : Adj n := fun i =>
  if i = u then v :: a i else a i

def transposeAdj (a : Adj n) : Adj n :=
  (edges a).foldl (fun out (u,v) => push out v u) (fun _ => [])

def transpose (m : Matrix n) : Matrix n := fun u v => m v u

theorem fold_reverse (es : List (Fin n × Fin n)) (a : Adj n) (u v : Fin n) :
    u ∈ es.foldl (fun out (i,j) => push out j i) a v ↔ u ∈ a v ∨ (u,v) ∈ es := by
  induction es generalizing a with
  | nil => simp
  | cons p es ih =>
    obtain ⟨i,j⟩ := p
    rw [List.foldl_cons, ih]
    by_cases h : v = j
    · subst j
      simp [push,or_assoc,or_comm,or_left_comm]
    · simp [push,h,Ne.symm h]

theorem transpose_correct (a : Adj n) (u v : Fin n) :
    v ∈ transposeAdj a u ↔ u ∈ a v := by
  simp [transposeAdj,fold_reverse,edges_mem]

def squareAdj (g : Adj n) : Adj n :=
  fun u => ((g u) ++ (g u).flatMap g).dedup

def squareMatrix (g : Matrix n) : Matrix n :=
  fun u v => g u v || (List.finRange n).any (fun w => g u w && g w v)

theorem squareAdj_correct (g : Adj n) (u v : Fin n) :
    v ∈ squareAdj g u ↔ v ∈ g u ∨ ∃ w ∈ g u, v ∈ g w := by simp [squareAdj]

theorem square_agreement (g : Adj n) :
    matrix (squareAdj g) = squareMatrix (matrix g) := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp [squareMatrix, matrix, squareAdj_correct, Bool.and_eq_true]

def heapTree : Adj 7 :=
  ![[1,2], [0,3,4], [0,5,6], [1], [1], [2], [2]]

def heapMatrix : Matrix 7 := matrix heapTree

/-- Cost in vertex slots and edge visits, assuming constant-time
indexed changes for each indegree increment or transpose insertion. -/
def linearBudget (g : Adj n) : ℕ := n + (edges g).length

theorem visit_count (g : Adj n) :
    linearBudget g = n + ((List.finRange n).map (fun u => (g u).length)).sum := by
  have aux (vs : List (Fin n)) :
      (vs.flatMap fun u => (g u).map fun v => (u,v)).length =
        (vs.map fun u => (g u).length).sum := by
    induction vs with
    | nil => rfl
    | cons u us ih => simp [ih]
  exact congrArg (n + ·) (aux _)

end CLRS.GraphAlgorithms.Representation
