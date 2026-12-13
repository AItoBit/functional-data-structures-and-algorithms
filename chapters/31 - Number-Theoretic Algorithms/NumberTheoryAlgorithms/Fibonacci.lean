import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation

namespace CLRS.NumberTheoryAlgorithms.Fibonacci

def naive : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => naive n + naive (n+1)

theorem naive_correct (n : ℕ) : naive n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h j => simp [naive,Nat.fib_add_two,h,j]

def calls : ℕ → ℕ
  | 0 | 1 => 1
  | n+2 => 1+calls n+calls (n+1)

theorem calls_exact (n : ℕ) : calls n + 1 = 2*Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h j =>
    rw [calls,show n+2+1 = (n+1)+2 by omega,Nat.fib_add_two]
    omega

def rolling : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 =>
    let (a,b) := rolling n
    (b,a+b)

theorem rolling_correct (n : ℕ) : rolling n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rolling,ih,Nat.fib_add_two]

def squares {M : Type} [Monoid M] (a : M) (n : ℕ) : M :=
  if n = 0 then 1 else
    let h := squares a (n/2)
    if n%2=0 then h*h else h*h*a
termination_by n
decreasing_by omega

theorem squares_correct {M : Type} [Monoid M] (a : M) (n : ℕ) : squares a n = a^n := by
  rw [squares]
  split
  · simp_all
  · have half := squares_correct a (n/2)
    rw [half]
    dsimp only
    rw [← pow_add]
    split
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega
termination_by n
decreasing_by omega

def depth (n : ℕ) : ℕ := if n=0 then 0 else depth (n/2)+1
termination_by n
decreasing_by omega

theorem depth_le (n k : ℕ) (bound : n < 2^k) : depth n ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simpa using bound
    simp [this,depth]
  | succ k ih =>
    rw [depth]
    split
    · exact Nat.zero_le _
    · apply Nat.succ_le_succ (ih _ _)
      rw [Nat.pow_succ] at bound
      omega

def step : Matrix (Fin 2) (Fin 2) ℕ := !![0,1;1,1]

theorem matrix_pair (n : ℕ) :
    (step^n) 1 0 = Nat.fib n ∧ (step^n) 1 1 = Nat.fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    change (step^n) 1 0 * 0 + (step^n) 1 1 * 1 = Nat.fib (n+1) ∧
      (step^n) 1 0 * 1 + (step^n) 1 1 * 1 = Nat.fib (n+2)
    simp [ih.1,ih.2,Nat.fib_add_two]

theorem logarithmic_fib (n : ℕ) : (squares step n) 1 0 = Nat.fib n := by
  rw [squares_correct]
  exact (matrix_pair n).1

end CLRS.NumberTheoryAlgorithms.Fibonacci
