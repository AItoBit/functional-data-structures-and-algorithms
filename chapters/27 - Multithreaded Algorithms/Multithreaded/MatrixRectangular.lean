import Multithreaded.MatrixWork
import Mathlib.Data.List.FinRange

namespace CLRS.Multithreaded.Matrix

/-- Balanced reduction for an arbitrary number of inner-product terms. -/
def reduce [AddMonoid R] (xs : List R) : R :=
  match _hx : xs with
  | [] => 0
  | [a] => a
  | a::b::cs =>
    let m := (a::b::cs).length/2
    reduce ((a::b::cs).take m) + reduce ((a::b::cs).drop m)
termination_by xs.length
decreasing_by
  all_goals simp_all [List.length_take,List.length_drop]
  all_goals omega

theorem reduce_correct [AddMonoid R] (xs : List R) : reduce xs = xs.sum := by
  cases hx : xs with
  | nil => simp [reduce]
  | cons a tl =>
    cases ht : tl with
    | nil => simp [reduce]
    | cons b cs =>
      let m := (a::b::cs).length/2
      have l := reduce_correct ((a::b::cs).take m)
      have r := reduce_correct ((a::b::cs).drop m)
      rw [reduce.eq_def]
      change reduce ((a::b::cs).take m) + reduce ((a::b::cs).drop m) = _
      rw [l,r,← List.sum_append,List.take_append_drop]
termination_by xs.length
decreasing_by
  all_goals simp_all [m,List.length_take,List.length_drop]
  all_goals omega

def matVec [Add R] [Mul R] (a : Mat k R) (x : Axis k → R) : Axis k → R :=
  fun i => dot k (a i) x

theorem matVec_correct [AddMonoid R] [Mul R] (a : Mat k R) (x : Axis k → R) (i : Axis k) :
    matVec a x i = ((indices k).map fun j => a i j * x j).sum := dot_correct _ _ _

def matVecWork (k : ℕ) := 2^k * (2^k + (2^k-1))
def matVecSpan (k : ℕ) := 2*k+1

theorem matVec_work (k : ℕ) :
    (2^k)^2 ≤ matVecWork k ∧ matVecWork k ≤ 2*(2^k)^2 := by
  unfold matVecWork
  have l := Nat.mul_le_mul_left (2^k) (show (2^k:ℕ) ≤ 2^k + (2^k-1) by omega)
  have u := Nat.mul_le_mul_left (2^k) (show (2^k:ℕ) + (2^k-1) ≤ 2*2^k by omega)
  constructor
  · convert l using 1; ring
  · convert u using 1; ring

def rectangular [AddMonoid R] [Mul R] (a : Fin p → Fin q → R) (b : Fin q → Fin r → R) :
    Fin p → Fin r → R :=
  fun i j => reduce ((List.finRange q).map fun k => a i k * b k j)

theorem rectangular_correct [AddMonoid R] [Mul R] (a : Fin p → Fin q → R)
    (b : Fin q → Fin r → R) (i : Fin p) (j : Fin r) :
    rectangular a b i j = ((List.finRange q).map fun k => a i k * b k j).sum :=
  reduce_correct _

end CLRS.Multithreaded.Matrix
