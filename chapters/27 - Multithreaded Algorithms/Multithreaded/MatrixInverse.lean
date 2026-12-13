import Multithreaded.MatrixTranspose
import Multithreaded.MatrixWork
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace CLRS.Multithreaded.MatrixInverse

open Matrix

/-- Block identities for one Schur-complement inverse step. The argument
works over a noncommutative ring, including rings of square matrices. -/
theorem schur_left_inverse {R : Type} [Ring R] (b c t d bi si : R)
    (hb : b*bi = 1) (hs : (d-c*bi*t)*si = 1) :
    let q := bi*t
    let w := c*bi
    let x := bi+q*si*w
    let y := -(q*si)
    let z := -(si*w)
    b*x+t*z = 1 ∧ b*y+t*si = 0 ∧ c*x+d*z = 0 ∧ c*y+d*si = 1 := by
  dsimp
  have hbt : b*(bi*t) = t := by rw [← mul_assoc,hb,one_mul]
  have hs' : d*si - c*(bi*t)*si = 1 := by
    calc
      _ = (d-c*bi*t)*si := by noncomm_ring
      _ = _ := hs
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = b*bi + (b*(bi*t)-t)*si*(c*bi) := by noncomm_ring
      _ = _ := by simp [hb,hbt]
  · calc
      _ = (t-b*(bi*t))*si := by noncomm_ring
      _ = _ := by simp [hbt]
  · calc
      _ = (1-(d*si-c*(bi*t)*si))*(c*bi) := by noncomm_ring
      _ = _ := by simp [hs']
  · calc
      _ = d*si-c*(bi*t)*si := by noncomm_ring
      _ = _ := hs'

/-- The guarded recursive inverse uses only Strassen matrix products,
entrywise arithmetic, block extraction, and scalar inversion. The input
must admit the leading-block and Schur-complement inversions. -/
def inverse : (k : ℕ) → Mat k Rat → Option (Mat k Rat)
  | 0, a =>
    let x := a () ()
    if x = 0 then none else some (fun _ _ => 1/x)
  | k+1, a => do
    let bi ← inverse k (block a false false)
    let t := block a false true
    let c := block a true false
    let d := block a true true
    let q := strassen k bi t
    let w := strassen k c bi
    let si ← inverse k (sub d (strassen k w t))
    let v := strassen k si w
    let u := strassen k q si
    let x := add bi (strassen k q v)
    pure (assemble x (fun i j => -(u i j)) (fun i j => -(v i j)) si)

def work : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*work k + 6*Matrix.strassenWork k + 4*4^k

/-- Each recursion level has two dependent inversions and a quadratic
logarithmic cost for its bounded number of Strassen products. -/
def span : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*span k + 100*(k+1)^2

theorem work_bound (k : ℕ) : work k ≤ 10*7^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 4^k ≤ 7^k := Nat.pow_le_pow_left (by decide) _
    have recurrence := Matrix.strassen_work k
    simp only [work,pow_succ]
    omega

theorem span_bound (k : ℕ) : span k ≤ 601*2^k := by
  have exactSpan (i : ℕ) : span i + 100*(i^2+4*i+6) = 601*2^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      calc
        _ = 2*(span i + 100*(i^2+4*i+6)) := by simp only [span,Nat.succ_eq_add_one]; ring
        _ = _ := by rw [ih,pow_succ]; ring
  have eq := exactSpan k
  omega

end CLRS.Multithreaded.MatrixInverse
