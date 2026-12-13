import ShortestPaths.Constraints
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CLRS.ShortestPaths.Constraints

def exercise1 : List (Constraint (Fin 6)) :=
  [⟨1,0,1⟩,⟨3,0,-4⟩,⟨2,1,2⟩,⟨4,1,7⟩,⟨5,1,5⟩,
   ⟨5,2,10⟩,⟨1,3,2⟩,⟨0,4,-1⟩,⟨3,4,3⟩,⟨2,5,-8⟩]

def exercise2 : List (Constraint (Fin 5)) :=
  [⟨1,0,4⟩,⟨4,0,5⟩,⟨3,1,-6⟩,⟨1,2,1⟩,⟨0,3,3⟩,
   ⟨2,3,5⟩,⟨4,3,10⟩,⟨2,4,-4⟩,⟨3,4,-8⟩]

def sectionFigure : List (Constraint (Fin 5)) :=
  [⟨1,0,0⟩,⟨4,0,-1⟩,⟨4,1,1⟩,⟨0,2,5⟩,⟨0,3,4⟩,⟨2,3,-1⟩,⟨2,4,-3⟩,⟨3,4,-3⟩]

theorem exercise1_solution : Feasible exercise1 ![-5,-3,0,-1,-6,-8] :=
  (check_spec _ _).mp (by decide)

theorem exercise2_infeasible : ¬∃ x, Feasible exercise2 x := by
  intro h
  obtain ⟨d,e⟩ := (solve_exact exercise2).mpr h
  have none : solve exercise2 = none := by rfl
  rw [none] at e
  contradiction

theorem sectionFigure_labels :
    (List.finRange 5).map (labels sectionFigure 5) = [-5,-3,0,-1,-4] := by decide

/-- Two directed bounds encode one equality (x_v=x_u+c). -/
def equality (u v : V) (c : ℤ) : List (Constraint V) := [⟨u,v,c⟩,⟨v,u,-c⟩]

theorem equality_spec (x : V → ℤ) (u v : V) (c : ℤ) :
    Feasible (equality u v c) x ↔ x v = x u+c := by
  simp [equality,Feasible]
  omega

/-- Anchor-relative bounds are the two directed constraint formats for single-variable
inequalities. Translating the anchor to zero makes them absolute bounds. -/
theorem anchored_upper (x : Option V → ℤ) (v : V) (c : ℤ) :
    Feasible [⟨none,some v,c⟩] x ↔ x (some v)-x none ≤ c := by
  simp only [Feasible,List.mem_singleton,forall_eq]
  omega

theorem anchored_lower (x : Option V → ℤ) (v : V) (c : ℤ) :
    Feasible [⟨some v,none,-c⟩] x ↔ c ≤ x (some v)-x none := by
  simp only [Feasible,List.mem_singleton,forall_eq]
  omega

theorem sum_maximal [DecidableEq V] [Fintype V] (cs : List (Constraint V))
    (x : V → ℤ) (h : Feasible cs x) (normalized : ∀ v, x v ≤ 0) :
    (∑ v, x v) ≤ ∑ v, labels cs (Fintype.card V) v := by
  exact Finset.sum_le_sum (fun v _ => labels_greatest cs _ x h normalized v)

theorem labels_attain_zero [DecidableEq V] [Fintype V] [Nonempty V]
    (cs : List (Constraint V)) (h : NoNegativeClosedWalk cs) :
    ∃ v, labels cs (Fintype.card V) v = 0 := by
  classical
  by_contra! hne
  let d := labels cs (Fintype.card V)
  have shifted : Feasible cs (fun v => d v+1) :=
    (translate_iff cs d 1).2 (labels_feasible_of_nonnegative cs h)
  have nonpos (v : V) : d v+1 ≤ 0 := by
    have hle : d v ≤ 0 := labels_le_zero cs (Fintype.card V) v
    have hn : d v ≠ 0 := hne v
    omega
  let v : V := Classical.choice inferInstance
  have bad := labels_greatest cs (Fintype.card V) _ shifted nonpos v
  change d v+1 ≤ d v at bad
  omega

/-- The nonpositive labels minimize the span among all feasible potentials.
Here a and b are minimizing vertices of the competitor and the labels,
and m is a maximizing vertex of the competitor. -/
theorem span_minimal [DecidableEq V] [Fintype V] (cs : List (Constraint V))
    (x : V → ℤ) (hx : Feasible cs x)
    (a b m : V) (minX : ∀ v, x a ≤ x v) (maxX : ∀ v, x v ≤ x m)
    (minD : ∀ v, labels cs (Fintype.card V) b ≤ labels cs (Fintype.card V) v) :
    ∃ z, labels cs (Fintype.card V) z = 0 ∧
      (∀ v, labels cs (Fintype.card V) v ≤ labels cs (Fintype.card V) z) ∧
      (∀ v, labels cs (Fintype.card V) b ≤ labels cs (Fintype.card V) v) ∧
      labels cs (Fintype.card V) z-labels cs (Fintype.card V) b ≤ x m-x a := by
  haveI : Nonempty V := ⟨m⟩
  obtain ⟨z,hz⟩ := labels_attain_zero cs (feasible_closed_walk hx)
  refine ⟨z,hz,fun v => hz ▸ labels_le_zero cs _ v,minD,?_⟩
  have norm : Feasible cs (fun v => x v + -x m) := (translate_iff cs x (-x m)).2 hx
  have mx (v : V) : x v + -x m ≤ 0 := by have := maxX v; omega
  have bound := labels_greatest cs (Fintype.card V) _ norm mx b
  have := minX b
  omega

/-- Linear-programming formulation for a pair of vertices: every feasible
potential difference is a lower bound on any walk from the first to the second,
and a feasible distance potential attaining that bound is optimal. -/
theorem pair_objective {cs : List (Constraint V)} {s t vs w}
    (walk : Walk cs s t vs w) (d : V → ℤ) (feasible : Feasible cs d)
    (tight : d t-d s = w) :
    Feasible cs d ∧ ∀ x, Feasible cs x → x t-x s ≤ d t-d s := by
  refine ⟨feasible,?_⟩
  intro x hx
  have h := walk_bound hx walk
  omega

/-- Integer rounding leaves each integer left-hand side unchanged as far
as satisfaction of a real upper bound is concerned. -/
theorem integers_floor (a b : ℤ) (c : ℝ) :
    ((a : ℝ) - (b : ℝ) ≤ c) ↔ a-b ≤ ⌊c⌋ := by
  rw [Int.le_floor,Int.cast_sub]

/-- Visit cost counts the edge observations only. An explicit materialization
of the zero labels may require an additional linear initialization. -/
def zeroPassBudget (vertices edges : ℕ) := (vertices+1)*edges
theorem zeroPassBudget_le (n m : ℕ) (hn : 1 ≤ n) : zeroPassBudget n m ≤ 2*n*m := by
  unfold zeroPassBudget
  apply Nat.mul_le_mul_right
  omega

end CLRS.ShortestPaths.Constraints
