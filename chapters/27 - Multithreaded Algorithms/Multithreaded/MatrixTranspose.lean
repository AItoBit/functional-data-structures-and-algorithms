import Multithreaded.Matrix
import Mathlib.Tactic.Ring

namespace CLRS.Multithreaded.Matrix

def transposed (a : Mat k R) : Mat k R := fun i j => a j i

/-- Transpose two opposite blocks by exchanging their scalar entries.
The four recursive paired-quadrant exchanges have disjoint writes. -/
def swapTransposed : (k : ℕ) → Mat k R → Mat k R → Mat k R × Mat k R
  | 0, a, b => (b,a)
  | k+1, a, b =>
    let p00 := swapTransposed k (block a false false) (block b false false)
    let p01 := swapTransposed k (block a false true) (block b true false)
    let p10 := swapTransposed k (block a true false) (block b false true)
    let p11 := swapTransposed k (block a true true) (block b true true)
    (assemble p00.1 p01.1 p10.1 p11.1,assemble p00.2 p10.2 p01.2 p11.2)

theorem swap_transposed (k : ℕ) (a b : Mat k R) :
    swapTransposed k a b = (transposed b,transposed a) := by
  induction k with
  | zero =>
    apply Prod.ext
    all_goals
      funext i j
      cases i
      cases j
      rfl
  | succ k ih =>
    apply Prod.ext
    all_goals
      funext ⟨i,x⟩ ⟨j,y⟩
      cases i <;> cases j <;> simp [swapTransposed,ih,assemble,transposed,block]

/-- Transpose diagonal blocks and exchange the off-diagonal pair.
The operation returns value views of the original quadrants. Its work
model interprets the leaf operations as swaps of mutable cells. -/
def transposeRecursive : (k : ℕ) → Mat k R → Mat k R
  | 0, a => a
  | k+1, a =>
    let d0 := transposeRecursive k (block a false false)
    let d1 := transposeRecursive k (block a true true)
    let pair := swapTransposed k (block a false true) (block a true false)
    assemble d0 pair.1 pair.2 d1

theorem transpose_correct (k : ℕ) (a : Mat k R) :
    transposeRecursive k a = transposed a := by
  induction k with
  | zero =>
    funext i j
    cases i
    cases j
    rfl
  | succ k ih =>
    funext ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j <;>
      simp [transposeRecursive,ih,assemble,transposed,block,swap_transposed]

def swaps : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*swaps k + 4^k

theorem swaps_exact (k : ℕ) : 2*swaps k + 2^k = 4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [swaps,Nat.pow_succ]
    omega

/-- A swap itself takes a single unit. The modeled fork depth of the
nested parallel loops is k per loop. -/
def transposeParallelSpan (k : ℕ) := 2*k+1
def transposeSerialInnerSpan (k : ℕ) := k+2^k

theorem nested_transpose_span (k : ℕ) :
    2^k ≤ transposeSerialInnerSpan k ∧ transposeSerialInnerSpan k ≤ 2*2^k := by
  have b : k+1 ≤ 2^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ]; omega
  unfold transposeSerialInnerSpan
  omega

end CLRS.Multithreaded.Matrix
