import SearchTrees.Core
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CLRS.SearchTrees.Enumeration

def toMathlib : Tree α → _root_.Tree α
  | .empty => .nil
  | .node l x r => .node x (toMathlib l) (toMathlib r)

def fromMathlib : _root_.Tree α → Tree α
  | .nil => .empty
  | .node x l r => .node (fromMathlib l) x (fromMathlib r)

@[simp] theorem to_from (t : _root_.Tree α) : toMathlib (fromMathlib t) = t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr => simp [toMathlib, fromMathlib, ihl, ihr]

@[simp] theorem from_to (t : Tree α) : fromMathlib (toMathlib t) = t := by
  induction t with
  | empty => rfl
  | node l x r ihl ihr => simp [toMathlib, fromMathlib, ihl, ihr]

@[simp] theorem to_nodes (t : Tree α) : (toMathlib t).numNodes = size t := by
  induction t with
  | empty => rfl
  | node l x r ihl ihr => simp [toMathlib, size, ihl, ihr]

@[simp] theorem from_nodes (t : _root_.Tree α) : size (fromMathlib t) = t.numNodes := by
  rw [← to_nodes, to_from]

def shapesEquiv (n : ℕ) :
    { t : Tree Unit // size t = n } ≃ ↥(_root_.Tree.treesOfNumNodesEq n) where
  toFun t := ⟨toMathlib t.val, _root_.Tree.mem_treesOfNumNodesEq.mpr (by simp [t.property])⟩
  invFun t := ⟨fromMathlib t.val, by simpa using (_root_.Tree.mem_treesOfNumNodesEq.mp t.property)⟩
  left_inv t := by apply Subtype.ext; simp
  right_inv t := by apply Subtype.ext; simp

instance shapeFintype (n : ℕ) : Fintype { t : Tree Unit // size t = n } :=
  Fintype.ofEquiv _ (shapesEquiv n).symm

def count (n : ℕ) : ℕ := Fintype.card { t : Tree Unit // size t = n }

theorem count_catalan (n : ℕ) : count n = catalan n := by
  rw [count, Fintype.card_congr (shapesEquiv n), Fintype.card_coe,
    _root_.Tree.treesOfNumNodesEq_card_eq_catalan]

theorem count_zero : count 0 = 1 := by rw [count_catalan,catalan_zero]

theorem count_succ (n : ℕ) :
    count (n+1) = ∑ i : Fin (n+1), count i * count (n-i) := by
  simp only [count_catalan, catalan_succ]

theorem count_choose (n : ℕ) : count n = Nat.choose (2*n) n / (n+1) := by
  rw [count_catalan,catalan_eq_centralBinom_div,Nat.centralBinom]

open PowerSeries
open scoped PowerSeries

/-- Rational formal generating series of the ordered binary-tree shapes. -/
noncomputable def series : ℚ⟦X⟧ := PowerSeries.mk fun n => count n

theorem series_coeff (n : ℕ) : coeff ℚ n series = count n := PowerSeries.coeff_mk _ _

theorem series_constant : constantCoeff ℚ series = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,series_coeff,count_zero]
  rfl

theorem series_equation : series = 1 + X * series * series := by
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, series_constant]
  | succ n =>
    rw [map_add, coeff_one]
    simp only [Nat.succ_ne_zero, if_false, zero_add]
    rw [mul_assoc, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_mul, series_coeff]
    simp only [series_coeff, count_catalan]
    rw [catalan_succ']
    push_cast
    rfl

/-- The branch of the formal square root with constant term one. -/
noncomputable def sqrtBranch : ℚ⟦X⟧ := 1 - 2 * X * series

theorem sqrtBranch_constant : constantCoeff ℚ sqrtBranch = 1 := by
  simp [sqrtBranch]

theorem sqrtBranch_square : sqrtBranch ^ 2 = 1 - 4 * (X : ℚ⟦X⟧) := by
  have E := series_equation
  unfold sqrtBranch
  linear_combination (-4 * X) * E

/-- The quotient expression is written after clearing 2X, since X is not a
unit in the ring of formal power series. -/
theorem series_closed_form : 2 * X * series = 1 - sqrtBranch := by
  unfold sqrtBranch
  ring

end CLRS.SearchTrees.Enumeration
