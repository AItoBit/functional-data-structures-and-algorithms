import DynamicProgramming.MatrixChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

namespace CLRS.DynamicProgramming.MatrixChain

open IntervalDP

/-- Dimensions are intrinsic to the materialized arrays. All intermediate
products are allocated before the enclosing dot products are evaluated. -/
abbrev Stored (R : Type*) (p : ℕ → ℕ) (i j : ℕ) :=
  Vector (Vector R (p j)) (p i)

def toMatrix (a : Stored R p i j) : Mat R p i j :=
  fun x y => (a.get x).get y

def fromMatrix (a : Mat R p i j) : Stored R p i j :=
  Vector.ofFn (fun x => Vector.ofFn (fun y => a x y))

@[simp] theorem toMatrix_fromMatrix (a : Mat R p i j) : toMatrix (fromMatrix a) = a := by
  ext x y
  simp [toMatrix, fromMatrix, Vector.get]

/-- Every dot product has exactly p(k) scalar multiplication positions. -/
def dotIndices (p : ℕ → ℕ) (k : ℕ) := List.finRange (p k)

@[simp] theorem dot_count (p : ℕ → ℕ) (k : ℕ) : (dotIndices p k).length = p k :=
  List.length_finRange

def productStored [Semiring R] (a : Stored R p i k) (b : Stored R p k j) :
    Stored R p i j :=
  fromMatrix (fun x y =>
    ((dotIndices p k).map (fun z => toMatrix a x z * toMatrix b z y)).sum)

theorem product_decode [Semiring R] (a : Stored R p i k) (b : Stored R p k j) :
    toMatrix (productStored a b) = toMatrix a * toMatrix b := by
  rw [productStored, toMatrix_fromMatrix]
  ext x y
  simp [dotIndices, ← List.ofFn_eq_map, List.sum_ofFn, Matrix.mul_apply]

/-- The arithmetic interpreter rebuilds one array per internal plan node.
Its charge counts the multiplication positions in all rectangular outputs. -/
def execute {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Stored R p i (i+1))
    (t : Plan) (i j : ℕ) (h : Shape t (j-i)) : Stored R p i j × ℕ :=
  match t with
  | .leaf =>
    have e : i+1 = j := by simp only [Shape] at h; omega
    (e ▸ a i, 0)
  | .split k l r =>
    have hl : Shape l ((i+k)-i) := by simpa using h.2.2.1
    have hr : Shape r (j-(i+k)) := by
      have e : j-(i+k) = j-i-k := by omega
      exact e ▸ h.2.2.2
    let x := execute p a l i (i+k) hl
    let y := execute p a r (i+k) j hr
    (productStored x.1 y.1, x.2+y.2+p i * p (i+k) * p j)

theorem execute_spec {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Stored R p i (i+1))
    (t : Plan) (i j : ℕ) (h : Shape t (j-i)) :
    toMatrix (execute p a t i j h).1 = eval p (fun k => toMatrix (a k)) t i j h ∧
    (execute p a t i j h).2 = cost (penalty p) i (j-i) t := by
  induction t generalizing i j with
  | leaf =>
    have e : j=i+1 := by simp only [Shape] at h; omega
    subst j
    exact ⟨rfl,rfl⟩
  | split k l r il ir =>
    obtain ⟨hk,hrange,hs,ht⟩ := h
    have p₁ : Shape l ((i+k)-i) := by simpa using hs
    have p₂ : Shape r (j-(i+k)) := by
      have e : j-(i+k) = j-i-k := by omega
      exact e ▸ ht
    obtain ⟨dl,cl⟩ := il i (i+k) p₁
    obtain ⟨dr,cr⟩ := ir (i+k) j p₂
    simp only [execute, eval, product_decode, cost, dl, dr, cl, cr, penalty]
    have e : j-(i+k) = j-i-k := by omega
    have f : i+(j-i) = j := by omega
    simp [e,f,Nat.add_sub_cancel_left]

def multiplyStored {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Stored R p i (i+1))
    (n : ℕ) (hn : 0 < n) :=
  execute p a (order p n).plan 0 n (by simpa using (optimum p n hn).1)

theorem multiplyStored_spec {R : Type*} [Semiring R] (p : ℕ → ℕ) (a : ∀ i, Stored R p i (i+1))
    (n : ℕ) (hn : 0 < n) :
    toMatrix (multiplyStored p a n hn).1 = product p (fun i => toMatrix (a i)) 0 n ∧
    (multiplyStored p a n hn).2 = (order p n).value := by
  refine ⟨?_,?_⟩
  · exact (execute_spec p a ..).1.trans (eval_product ..)
  · exact (execute_spec p a ..).2.trans (optimum p n hn).2.1.symm

end CLRS.DynamicProgramming.MatrixChain
