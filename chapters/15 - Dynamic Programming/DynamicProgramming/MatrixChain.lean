import DynamicProgramming.IntervalDP
import Mathlib.Data.Matrix.Mul

namespace CLRS.DynamicProgramming.MatrixChain

open IntervalDP Matrix
open scoped Matrix

/-- For dimensions p₀ through pₙ, the i-th matrix has pᵢ rows and pᵢ₊₁ columns. -/
def penalty (p : ℕ → ℕ) : Penalty := fun i k w => p i * p (i+k) * p (i+w)

def order (p : ℕ → ℕ) (n : ℕ) := solve false (penalty p) n

def worstOrder (p : ℕ → ℕ) (n : ℕ) := solve true (penalty p) n

theorem optimum (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    Shape (order p n).plan n ∧ (order p n).value = cost (penalty p) 0 n (order p n).plan ∧
    ∀ q, Shape q n → (order p n).value ≤ cost (penalty p) 0 n q :=
  solve_optimal false (penalty p) n hn

theorem maximum (p : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    Shape (worstOrder p n).plan n ∧
    (worstOrder p n).value = cost (penalty p) 0 n (worstOrder p n).plan ∧
    ∀ q, Shape q n → cost (penalty p) 0 n q ≤ (worstOrder p n).value :=
  solve_optimal true (penalty p) n hn

/-- An optimal root split forces both of its chosen child plans to be
optimal. This applies to minimization and maximization. -/
theorem optimal_substructure {large : Bool} {p : Penalty} {i w k : ℕ} {l r : Plan}
    (shape : Shape (.split k l r) w)
    (best : ∀ q, Shape q w → Direction large (cost p i w (.split k l r)) (cost p i w q)) :
    (∀ q, Shape q k → Direction large (cost p i k l) (cost p i k q)) ∧
    ∀ q, Shape q (w-k) → Direction large (cost p (i+k) (w-k) r) (cost p (i+k) (w-k) q) := by
  obtain ⟨hk, hw, hl, hr⟩ := shape
  constructor
  · intro q hq
    have e := best (.split k q r) ⟨hk,hw,hq,hr⟩
    cases large <;> simp only [Direction,cost,Bool.false_eq_true,if_false,if_true] at * <;> omega
  · intro q hq
    have e := best (.split k l q) ⟨hk,hw,hl,hq⟩
    cases large <;> simp only [Direction,cost,Bool.false_eq_true,if_false,if_true] at * <;> omega

def dimensions (p : List ℕ) : ℕ → ℕ := fun i => p[i]?.getD 0

def exercise := order (dimensions [5,10,3,12,5,50,6]) 6

theorem exercise_answer :
    exercise.value = 2010 ∧ exercise.plan = .split 2 (.split 1 .leaf .leaf)
      (.split 2 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)) := by decide

def greedyDims := dimensions [1,1,2,3]

/-- At the root, split 1 is uniquely cheaper for the local product; either
way of completing the required two-matrix suffix then has total cost 9. -/
theorem greedy_fails :
    penalty greedyDims 0 1 3 < penalty greedyDims 0 2 3 ∧
    cost (penalty greedyDims) 0 3 (.split 1 .leaf (.split 1 .leaf .leaf)) = 9 ∧
    (order greedyDims 3).value = 8 := by decide

abbrev Mat (R : Type*) (p : ℕ → ℕ) (i j : ℕ) := Matrix (Fin (p i)) (Fin (p j)) R

/-- The arithmetic product specified by a reconstructible table entry. The
middle matrix dimension is shared at the cut, so incompatibility cannot arise. -/
def eval {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1))
    (t : Plan) (i j : ℕ) (h : Shape t (j-i)) : Mat R p i j :=
  match t with
  | .leaf =>
    have he : i+1 = j := by simp only [Shape] at h; omega
    he ▸ a i
  | .split k l r =>
    have hl : Shape l ((i+k)-i) := by simpa using h.2.2.1
    have hr : Shape r (j-(i+k)) := by
      have e : j-(i+k) = j-i-k := by omega
      exact e ▸ h.2.2.2
    eval p a l i (i+k) hl * eval p a r (i+k) j hr

/-- The canonical right-associated product, with the identity on the empty
interval and a totalizing zero value for out-of-order endpoints. -/
def product {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1))
    (i j : ℕ) : Mat R p i j :=
  if _h : i < j then a i * product p a (i+1) j
  else if e : i = j then e ▸ (1 : Mat R p i i) else 0
termination_by j-i
decreasing_by omega

theorem product_same {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1)) (i : ℕ) :
    product p a i i = 1 := by rw [product, dif_neg (lt_irrefl _), dif_pos rfl]

theorem product_join {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1))
    (i k j : ℕ) (hk : i ≤ k) (hj : k ≤ j) :
    product p a i k * product p a k j = product p a i j := by
  by_cases e : i = k
  · subst k
    rw [product_same, Matrix.one_mul]
  · have f : i < k := by omega
    have g : i < j := f.trans_le hj
    conv_lhs => lhs; rw [product,dif_pos f]
    conv_rhs => rw [product,dif_pos g]
    rw [Matrix.mul_assoc, product_join p a (i+1) k j (by omega) hj]
termination_by k-i
decreasing_by omega

theorem eval_product {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1))
    (t : Plan) (i j : ℕ) (h : Shape t (j-i)) : eval p a t i j h = product p a i j := by
  induction t generalizing i j with
  | leaf =>
    have e : j = i+1 := by simp only [Shape] at h; omega
    subst j
    rw [product, dif_pos (Nat.lt_succ_self _), product_same, Matrix.mul_one]
    rfl
  | split k l r hl hr =>
    obtain ⟨hk,hb,lin,rin⟩ := h
    simp only [eval]
    rw [hl,hr,product_join p a i (i+k) j (by omega) (by omega)]

/-- Interpret the optimal plan to multiply the actual input matrices. -/
def multiply {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1))
    (n : ℕ) (hn : 0 < n) : Mat R p 0 n :=
  eval p a (order p n).plan 0 n (by simpa using (optimum p n hn).1)

theorem multiply_spec {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Mat R p i (i+1))
    (n : ℕ) (hn : 0 < n) : multiply p a n hn = product p a 0 n :=
  eval_product ..

end CLRS.DynamicProgramming.MatrixChain
