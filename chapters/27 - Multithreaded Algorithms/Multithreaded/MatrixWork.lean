import Multithreaded.Matrix
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace CLRS.Multithreaded.Matrix

/-- Arithmetic work, charging one unit per multiply or add. -/
def scalarWork : ℕ → ℕ
  | 0 => 1
  | k+1 => 8*scalarWork k + 4^(k+1)

theorem scalar_work (k : ℕ) : scalarWork k + 4^k = 2*8^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scalarWork,Nat.pow_succ]
    omega

def strassenWork : ℕ → ℕ
  | 0 => 1
  | k+1 => 7*strassenWork k + 18*4^k

theorem strassen_work (k : ℕ) : strassenWork k + 6*4^k = 7*7^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [strassenWork,Nat.pow_succ]
    omega

def accumulateWork : ℕ → ℕ
  | 0 => 2
  | k+1 => 8*accumulateWork k

theorem accumulate_work (k : ℕ) : accumulateWork k = 2*8^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [accumulateWork,ih,Nat.pow_succ]; ring

/-- Charge a binary parallel loop one unit per level, scalar arithmetic
one unit, and constant fork/join plumbing per block level. -/
def recursiveSpan : ℕ → ℕ
  | 0 => 1
  | k+1 => recursiveSpan k + 2*k+3

def strassenSpan : ℕ → ℕ
  | 0 => 1
  | k+1 => strassenSpan k + 4*k+5

def accumulateSpan : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*accumulateSpan k+1

theorem recursive_span (k : ℕ) : recursiveSpan k = (k+1)^2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [recursiveSpan,ih]; ring

theorem strassen_span (k : ℕ) : strassenSpan k = (k+1)*(2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [strassenSpan,ih]; ring

theorem accumulate_span (k : ℕ) : accumulateSpan k + 1 = 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [accumulateSpan, Nat.pow_succ]
    omega

/-- Rectangular outer parallel loops followed by an independent balanced
reduction for each inner product. -/
def rectangularWork (p q r : ℕ) : ℕ := p*r*(q+(q-1))
def rectangularSpan (p q r : ℕ) : ℕ := Nat.clog 2 p + Nat.clog 2 r +
  Nat.clog 2 q + 1
def serialInnerSpan (k : ℕ) : ℕ := 2*k+2*2^k+1

theorem rectangular_work_bounds (p q r : ℕ) :
    p*q*r ≤ rectangularWork p q r ∧ rectangularWork p q r ≤ 2*p*q*r := by
  unfold rectangularWork
  have lower : q ≤ q + (q-1) := by omega
  have upper : q + (q-1) ≤ 2*q := by omega
  constructor
  · have := Nat.mul_le_mul_left (p*r) lower
    convert this using 1; ring
  · have := Nat.mul_le_mul_left (p*r) upper
    convert this using 1; ring

theorem parallel_dot_span (k : ℕ) : rectangularSpan (2^k) (2^k) (2^k) = 3*k+1 := by
  simp [rectangularSpan,Nat.clog_pow (b:=2) _ (by decide : 1 < 2)]
  omega

theorem serial_inner_span_bounds (k : ℕ) :
    2^k ≤ serialInnerSpan k ∧ serialInnerSpan k ≤ 5*2^k := by
  have hk : k+1 ≤ 2^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ]; omega
  unfold serialInnerSpan
  omega

/-- Estimates for the comparison in 27-2(c), ignoring constants. -/
theorem million_vs_ten_million :
    1000^3 / 1000 = (1000000 : ℕ) ∧
    1000^3 / (Nat.clog 2 1000)^2 = (10000000 : ℕ) := by
  have upper : Nat.clog 2 1000 ≤ 10 :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (by decide)
  have lower : 9 < Nat.clog 2 1000 :=
    (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mp (by decide)
  have exactLog : Nat.clog 2 1000 = 10 := by omega
  rw [exactLog]
  decide

end CLRS.Multithreaded.Matrix
