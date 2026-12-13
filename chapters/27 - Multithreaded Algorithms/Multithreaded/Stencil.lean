import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace CLRS.Multithreaded.Stencil

abbrev Field (α : Type) := ℕ → ℕ → α
abbrev Rule (α : Type) := Field α → ℕ → ℕ → α

def Earlier (i j x y : ℕ) : Prop := x ≤ i ∧ y ≤ j ∧ (x ≠ i ∨ y ≠ j)

instance (i j x y : ℕ) : Decidable (Earlier i j x y) := by
  unfold Earlier
  infer_instance

def Local (rule : Rule α) : Prop :=
  ∀ a b i j, (∀ x y, Earlier i j x y → a x y = b x y) → rule a i j = rule b i j

/-- This mathematical recurrence has one well-founded call for each
dependency the rule requests. Entries outside that dependency region
are immaterial by locality. -/
def reference (rule : Rule α) (default : α) (i j : ℕ) : α :=
  rule (fun x y =>
    if _h : Earlier i j x y then reference rule default x y else default) i j
termination_by i+j
decreasing_by unfold Earlier at _h; omega

theorem reference_step (rule : Rule α) (default : α) (localRule : Local rule) (i j : ℕ) :
    reference rule default i j = rule (reference rule default) i j := by
  rw [reference.eq_def]
  apply localRule
  intro x y h
  simp [h]

/-- Every entry on the same antidiagonal can be evaluated independently.
All updates read the previous field. -/
def wave (rule : Rule α) (n level : ℕ) (a : Field α) : Field α :=
  fun i j => if i < n ∧ j < n ∧ i+j = level then rule a i j else a i j

def waves (rule : Rule α) (default : α) (n : ℕ) : ℕ → Field α
  | 0 => fun _ _ => default
  | t+1 => wave rule n t (waves rule default n t)

theorem wave_correct (rule : Rule α) (default : α) (localRule : Local rule)
    (n steps i j : ℕ) (hi : i < n) (hj : j < n) (h : i+j < steps) :
    waves rule default n steps i j = reference rule default i j := by
  induction steps generalizing i j with
  | zero => omega
  | succ steps ih =>
    by_cases eq : i+j = steps
    · simp only [waves,wave,hi,hj,eq,and_self,if_true]
      rw [reference_step rule default localRule]
      apply localRule
      intro x y old
      obtain ⟨leX,leY,ne⟩ := old
      exact ih x y (leX.trans_lt hi) (leY.trans_lt hj) (by omega)
    · simp [waves,wave,eq,ih i j hi hj (by omega)]

def calculate (rule : Rule α) (default : α) (n : ℕ) : Field α :=
  waves rule default n (2*n-1)

theorem calculate_correct (rule : Rule α) (default : α) (localRule : Local rule)
    (n i j : ℕ) (hi : i < n) (hj : j < n) :
    calculate rule default n i j = reference rule default i j :=
  wave_correct rule default localRule n (2*n-1) i j hi hj (by omega)

/-- A b×b subdivision evaluates 2b−1 antidiagonals in order. Subblocks
on one antidiagonal run independently. -/
def blockWork (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => b^2 * blockWork b k

def blockSpan (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (2*b-1) * blockSpan b k

theorem block_work (b k : ℕ) : blockWork b k = (b^k)^2 := by
  induction k with
  | zero => simp [blockWork]
  | succ k ih => simp only [blockWork,ih,Nat.pow_succ]; ring

theorem block_span (b k : ℕ) : blockSpan b k = (2*b-1)^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blockSpan,ih,Nat.pow_succ,Nat.mul_comm]

theorem quadrant_span (k : ℕ) : blockSpan 2 k = 3^k := by rw [block_span]
theorem ninths_span (k : ℕ) : blockSpan 3 k = 5^k := by rw [block_span]

theorem square_split_span (b : ℕ) (hb : 2 ≤ b) : b < 2*b-1 := by omega

/-- Along a grid whose north and west dependencies are both present,
the 2n−1 levels have a matching dependency chain. Balancing dispatch
inside each level charges at most the maximum depth of a level's fork
tree, in addition to the cell computation. -/
def diagonalWork (n : ℕ) := n*n
def diagonalCriticalPath (n : ℕ) := 2*n-1
def diagonalSpanWithDispatch (n launchDepth : ℕ) := diagonalCriticalPath n * (launchDepth+1)

theorem wave_model (n cost : ℕ) :
    diagonalSpanWithDispatch n cost ≤ 2*n*(cost+1) :=
  Nat.mul_le_mul_right _ (Nat.sub_le ..)

end CLRS.Multithreaded.Stencil
