import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel

namespace CLRS.Multithreaded.Matrix

/-- A matrix of side length 2^k. The leading Boolean selects a quadrant. -/
def Axis : ℕ → Type
  | 0 => Unit
  | k+1 => Bool × Axis k

abbrev Mat (k : ℕ) (R : Type) := Axis k → Axis k → R

def indices : (k : ℕ) → List (Axis k)
  | 0 => [()]
  | k+1 => (indices k).map (fun i => (false,i)) ++ (indices k).map (fun i => (true,i))

@[simp] theorem indices_length (k : ℕ) : (indices k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [indices,ih,Nat.pow_succ,Nat.mul_two]

def block (a : Mat (k+1) R) (i j : Bool) : Mat k R :=
  fun x y => a (i,x) (j,y)

def assemble (a b c d : Mat k R) : Mat (k+1) R
  | (false,i),(false,j) => a i j
  | (false,i),(true,j) => b i j
  | (true,i),(false,j) => c i j
  | (true,i),(true,j) => d i j

def add [Add R] (a b : Mat k R) : Mat k R := fun i j => a i j + b i j
def sub [Sub R] (a b : Mat k R) : Mat k R := fun i j => a i j - b i j

/-- The two outer loops are independent across output cells. -/
def multiply [AddMonoid R] [Mul R] (a b : Mat k R) : Mat k R :=
  fun i j => ((indices k).map fun l => a i l * b l j).sum

@[simp] theorem multiply_zero [AddMonoid R] [Mul R] (a b : Mat 0 R) (i j : Axis 0) :
    multiply a b i j = a i () * b () j := by simp [multiply,indices]

theorem multiply_block [AddMonoid R] [Mul R] (a b : Mat (k+1) R)
    (u v : Bool) (i j : Axis k) :
    multiply a b (u,i) (v,j) =
      multiply (block a u false) (block b false v) i j +
      multiply (block a u true) (block b true v) i j := by
  simp [multiply,indices,block,List.sum_append,List.map_map,Function.comp_def]

/-- Divide-and-conquer dot product, with independent half products. -/
def dot [Add R] [Mul R] : (k : ℕ) → (Axis k → R) → (Axis k → R) → R
  | 0, a, b => a () * b ()
  | k+1, a, b => dot k (fun i => a (false,i)) (fun i => b (false,i)) +
    dot k (fun i => a (true,i)) (fun i => b (true,i))

theorem dot_correct [AddMonoid R] [Mul R] (k : ℕ) (a b : Axis k → R) :
    dot k a b = ((indices k).map fun i => a i * b i).sum := by
  induction k with
  | zero => simp [dot,indices]
  | succ k ih => simp [dot,indices,ih,List.sum_append,List.map_map,Function.comp_def]

def parallelDot [Add R] [Mul R] (a b : Mat k R) : Mat k R :=
  fun i j => dot k (a i) (fun l => b l j)

theorem parallelDot_correct [AddMonoid R] [Mul R] (a b : Mat k R) :
    parallelDot a b = multiply a b := by
  funext i j
  exact dot_correct k (a i) (fun l => b l j)

/-- Multiply the eight block pairs before adding corresponding output blocks. -/
def recursive [Add R] [Mul R] : (k : ℕ) → Mat k R → Mat k R → Mat k R
  | 0, a, b => fun i j => a i () * b () j
  | k+1, a, b =>
    let p00 := recursive k (block a false false) (block b false false)
    let p01 := recursive k (block a false false) (block b false true)
    let p10 := recursive k (block a true false) (block b false false)
    let p11 := recursive k (block a true false) (block b false true)
    let q00 := recursive k (block a false true) (block b true false)
    let q01 := recursive k (block a false true) (block b true true)
    let q10 := recursive k (block a true true) (block b true false)
    let q11 := recursive k (block a true true) (block b true true)
    assemble (add p00 q00) (add p01 q01) (add p10 q10) (add p11 q11)

theorem recursive_correct [AddMonoid R] [Mul R] (k : ℕ) (a b : Mat k R) :
    recursive k a b = multiply a b := by
  induction k with
  | zero => funext i j; simp [recursive]
  | succ k ih =>
    funext ⟨u,i⟩ ⟨v,j⟩
    rw [multiply_block]
    cases u <;> cases v <;> simp [recursive,assemble,add,ih]

/-- Update each output quadrant twice in sequence. The four quadrants can
be scheduled in parallel, and no separate matrix of partial products is
needed. -/
def accumulate [Add R] [Mul R] : (k : ℕ) → Mat k R → Mat k R → Mat k R → Mat k R
  | 0, c, a, b => fun i j => c i j + a i () * b () j
  | k+1, c, a, b =>
    let r := fun i j => accumulate k
      (accumulate k (block c i j) (block a i false) (block b false j))
      (block a i true) (block b true j)
    assemble (r false false) (r false true) (r true false) (r true true)

theorem accumulate_correct [AddMonoid R] [Mul R] (k : ℕ) (c a b : Mat k R) :
    accumulate k c a b = add c (multiply a b) := by
  induction k with
  | zero => funext i j; simp [accumulate,add]
  | succ k ih =>
    funext ⟨u,i⟩ ⟨v,j⟩
    change _ = c (u,i) (v,j) + multiply a b (u,i) (v,j)
    rw [multiply_block]
    cases u <;> cases v <;> simp [accumulate,assemble,add,ih,block,add_assoc]

section Strassen
variable [Ring R]

theorem multiply_add_left (a b c : Mat k R) (i j : Axis k) :
    multiply (add a b) c i j = multiply a c i j + multiply b c i j := by
  unfold multiply
  induction indices k with
  | nil => simp
  | cons x xs ih => simp [add,add_mul,ih,add_assoc,add_left_comm,add_comm]

theorem multiply_add_right (a b c : Mat k R) (i j : Axis k) :
    multiply a (add b c) i j = multiply a b i j + multiply a c i j := by
  unfold multiply
  induction indices k with
  | nil => simp
  | cons x xs ih => simp [add,mul_add,ih,add_assoc,add_left_comm,add_comm]

theorem multiply_sub_left (a b c : Mat k R) (i j : Axis k) :
    multiply (sub a b) c i j = multiply a c i j - multiply b c i j := by
  unfold multiply
  induction indices k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [sub,sub_mul]
    abel

theorem multiply_sub_right (a b c : Mat k R) (i j : Axis k) :
    multiply a (sub b c) i j = multiply a b i j - multiply a c i j := by
  unfold multiply
  induction indices k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [sub,mul_sub]
    abel

/-- Seven independent recursive products with the chapter's ten input
linear combinations. The order of scalar multiplication is preserved,
so the algorithm works over noncommutative rings too. -/
def strassen : (k : ℕ) → Mat k R → Mat k R → Mat k R
  | 0, a, b => fun i j => a i () * b () j
  | k+1, a, b =>
    let a00 := block a false false
    let a01 := block a false true
    let a10 := block a true false
    let a11 := block a true true
    let b00 := block b false false
    let b01 := block b false true
    let b10 := block b true false
    let b11 := block b true true
    let p1 := strassen k a00 (sub b01 b11)
    let p2 := strassen k (add a00 a01) b11
    let p3 := strassen k (add a10 a11) b00
    let p4 := strassen k a11 (sub b10 b00)
    let p5 := strassen k (add a00 a11) (add b00 b11)
    let p6 := strassen k (sub a01 a11) (add b10 b11)
    let p7 := strassen k (sub a00 a10) (add b00 b01)
    assemble (add (sub (add p5 p4) p2) p6) (add p1 p2)
      (add p3 p4) (sub (sub (add p5 p1) p3) p7)

theorem strassen_correct (k : ℕ) (a b : Mat k R) : strassen k a b = multiply a b := by
  induction k with
  | zero => funext i j; simp [strassen]
  | succ k ih =>
    funext ⟨u,i⟩ ⟨v,j⟩
    rw [multiply_block]
    cases u <;> cases v <;>
      simp only [strassen,assemble,add,sub,ih,multiply_add_left,multiply_add_right,
        multiply_sub_left,multiply_sub_right] <;> abel

end Strassen

def materialize (a : Mat k R) : List (List R) :=
  (indices k).map fun i => (indices k).map (a i)

end CLRS.Multithreaded.Matrix
