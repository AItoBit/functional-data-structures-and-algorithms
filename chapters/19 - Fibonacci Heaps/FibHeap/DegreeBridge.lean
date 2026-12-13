import FibHeap.DegreeGeneral
import FibHeap.Core

namespace CLRS.FibHeap.Tree

/- This projection expects child-list order to be chronological unless
`newestFirst` is set. It disregards keys, marks and node identifiers. -/
mutual
  def shape (newestFirst : Bool) : Tree α → Degree.Shape
    | .node _ _ _ cs =>
      let sub := shapeForest newestFirst cs
      .node (if newestFirst then sub.reverse else sub)
  termination_by p => sizeOf p

  def shapeForest (newestFirst : Bool) : List (Tree α) → List Degree.Shape
    | [] => []
    | c::cs => shape newestFirst c :: shapeForest newestFirst cs
  termination_by cs => sizeOf cs
end

theorem shapeForest_eq (newestFirst : Bool) (cs : List (Tree α)) :
    shapeForest newestFirst cs = cs.map (shape newestFirst) := by
  induction cs with
  | nil => simp [shapeForest]
  | cons c cs ih => simp [shapeForest,ih]

theorem shape_degree (p : Tree α) (newestFirst : Bool) :
    (p.shape newestFirst).degree = p.degree := by
  cases p
  cases newestFirst <;> simp [shape,shapeForest_eq,Degree.Shape.degree,Degree.Shape.children,degree,children]

private theorem sum_length {α β : Type} (xs : List α) (f : α → List β) (g : α → ℕ)
    (h : ∀ x ∈ xs, (f x).length = g x) :
    (xs.flatMap f).length = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem shape_size (p : Tree α) (newestFirst : Bool) :
    (p.shape newestFirst).size = p.keys.length := by
  cases hp : p with
  | node i k b cs =>
    have e := sum_length cs keys (fun x => (shape newestFirst x).size)
      (fun x hx => (shape_size x newestFirst).symm)
    cases newestFirst <;>
      simp [shape, shapeForest_eq, Degree.Shape.size,keys,forestKeys_eq,List.map_map,Function.comp_def, Nat.add_comm,e]
termination_by sizeOf p
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hx) (by simp_wf)

theorem fib_size (p : Tree α) (newestFirst : Bool)
    (v : Degree.Shape.Valid 2 (p.shape newestFirst)) :
    Nat.fib (p.degree+2) ≤ p.keys.length := by
  simpa only [shape_degree,shape_size] using Degree.Shape.fib_size (p.shape newestFirst) v

theorem log_degree (p : Tree α) (newestFirst : Bool)
    (v : Degree.Shape.Valid 2 (p.shape newestFirst)) (hn : p.keys.length ≤ n) :
    (p.degree : ℝ) ≤ Real.logb goldenRatio n := by
  simpa only [shape_degree] using Degree.Shape.log_degree (p.shape newestFirst) v n (by simpa only [shape_size])

theorem generalized_degree (p : Tree α) (newestFirst : Bool)
    (hk : 0 < k) (v : Degree.Shape.Valid k (p.shape newestFirst)) (hn : p.keys.length ≤ n) :
    p.degree < (2*k)*(Nat.log 2 n+1) := by
  simpa only [shape_degree] using
    Degree.Shape.generalized_degree k hk (p.shape newestFirst) v n (by simpa only [shape_size])

end CLRS.FibHeap.Tree
