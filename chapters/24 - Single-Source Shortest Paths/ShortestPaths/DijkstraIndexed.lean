import ShortestPaths.Dijkstra
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.ShortestPaths.Dijkstra

abbrev DistTable (n : ℕ) := Vector (WithTop ℤ) n

def initIndexed (s : Fin n) : DistTable n := (Vector.replicate n ⊤).set s 0 s.isLt

def relaxIndexed (a : WithTop ℤ) (d : DistTable n) (edge : Fin n × ℤ) : DistTable n :=
  d.set edge.1 (min (d.get edge.1) (a + (edge.2 : WithTop ℤ))) edge.1.isLt

def rowIndexed (g : Adj n) (d : DistTable n) (u : Fin n) : DistTable n :=
  (g u).foldl (relaxIndexed (d.get u)) d

structure IndexedResult (n : ℕ) where
  dist : DistTable n
  order : List (Fin n)
  scans : ℕ
  edges : ℕ

/-- Count candidate inspections and relaxations. Each row relaxation
reads and writes individual indexed entries. -/
def runIndexed (g : Adj n) : ℕ → List (Fin n) → DistTable n → IndexedResult n
  | 0, _, d => ⟨d,[],0,0⟩
  | k+1, q, d =>
    match pop d.get q with
    | none => ⟨d,[],0,0⟩
    | some (u,us) =>
      let sub := runIndexed g k us (rowIndexed g d u)
      ⟨sub.dist,u::sub.order,q.length+sub.scans,(g u).length+sub.edges⟩

def indexedDijkstra (g : Adj n) (s : Fin n) : DistTable n :=
  (runIndexed g n (List.finRange n) (initIndexed s)).dist

theorem initIndexed_refines (s : Fin n) : (initIndexed s).get = initDist s := by
  funext x
  by_cases e : x = s
  · subst x
    simp [initIndexed,initDist,Vector.get]
  · have ne : x.val ≠ s.val := fun h => e (Fin.ext h)
    simp [initIndexed,initDist,Vector.get,e,ne,Ne.symm ne]

theorem relaxIndexed_refines (a : WithTop ℤ) (d : DistTable n) (edge : Fin n × ℤ) :
    (relaxIndexed a d edge).get = relax d.get a edge := by
  funext y
  by_cases e : y=edge.1
  · subst y
    simp [relaxIndexed,relax,Vector.get]
  · have ne : y.val ≠ edge.1.val := fun h => e (Fin.ext h)
    simp [relaxIndexed,relax,Vector.get,e,ne,Ne.symm ne]

theorem rowIndexed_refines (g : Adj n) (d : DistTable n) (x : Fin n) :
    (rowIndexed g d x).get = relaxRow g d.get x := by
  unfold rowIndexed relaxRow
  generalize hs : d.get x = a
  generalize hl : g x = es
  clear hs hl
  induction es generalizing d with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,ih,relaxIndexed_refines,List.foldl_cons]

theorem runIndexed_refines (g : Adj n) (k : ℕ) (q : List (Fin n)) (d : DistTable n) :
    (runIndexed g k q d).dist.get = run g k q d.get := by
  induction k generalizing q d with
  | zero => rfl
  | succ k ih =>
    cases e : pop d.get q with
    | none => simp [runIndexed,run,e]
    | some pair =>
      obtain ⟨u,us⟩ := pair
      simp only [runIndexed,run,e,ih,rowIndexed_refines]

theorem indexedDijkstra_refines (g : Adj n) (s : Fin n) :
    (indexedDijkstra g s).get = dijkstra g s := by
  simp [indexedDijkstra,dijkstra,runIndexed_refines,initIndexed_refines]

theorem indexedDijkstra_correct (g : Adj n) (s : Fin n) (nn : Nonnegative g) :
    Sound g s (indexedDijkstra g s).get ∧ ∀ v, Lower g s (indexedDijkstra g s).get v := by
  rw [indexedDijkstra_refines]
  exact dijkstra_correct g s nn

def triangular : ℕ → ℕ
  | 0 => 0
  | k+1 => k+1+triangular k

theorem triangular_formula (n : ℕ) : 2*triangular n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangular,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    omega

theorem runIndexed_work (g : Adj n) (k : ℕ) (q : List (Fin n)) (d : DistTable n)
    (h : q.length ≤ k) :
    let r := runIndexed g k q d
    r.order.Perm q ∧ r.scans = triangular q.length ∧
      r.edges = (q.map fun x => (g x).length).sum := by
  induction k generalizing q d with
  | zero =>
    have e : q = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst q
    exact ⟨.nil,rfl,rfl⟩
  | succ k ih =>
    cases e : pop d.get q with
    | none =>
      have nil := (pop_none _ _).mp e
      subst q
      simp [runIndexed,pop,triangular]
    | some pair =>
      obtain ⟨u,us⟩ := pair
      have p := (pop_spec _ _ _ _ e).1
      have len := p.length_eq
      simp only [List.length_cons] at len
      obtain ⟨order,scans,edges⟩ := ih us _ (by omega)
      simp only [runIndexed,e]
      refine ⟨(order.cons _).trans p.symm, ?_, ?_⟩
      · simp only [scans,len,triangular]
      · simpa only [edges,List.map_cons,List.sum_cons] using
          (p.map fun x => (g x).length).sum_eq.symm

theorem indexedDijkstra_work (g : Adj n) (s : Fin n) :
    let r := runIndexed g n (List.finRange n) (initIndexed s)
    r.order.Perm (List.finRange n) ∧ r.scans = triangular n ∧
      r.edges = ((List.finRange n).map fun x => (g x).length).sum := by
  simpa using runIndexed_work g n (List.finRange n) (initIndexed s) (by simp)

end CLRS.ShortestPaths.Dijkstra
