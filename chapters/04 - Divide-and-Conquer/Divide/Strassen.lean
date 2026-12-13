import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# §4.2. Matrix multiplication over a possibly noncommutative ring

The matrix indices are finite types. Splitting a matrix just reindexes its
rows and columns. The two recursive algorithms differ in how they form and
combine the recursive calls. In particular, the seven products multiply
their operands in the order shown in the text.
-/

namespace CLRS.Divide.Strassen
open Matrix

variable {R : Type*} [Ring R]

abbrev Square (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

/-- The outer two indices select an entry. The inner loop accumulates a dot product. -/
def straightforward {n : ℕ} (A B : Square n R) : Square n R :=
  Matrix.of fun i j => ∑ k, A i k * B k j

/-- Equation (4.8). -/
theorem straightforward_correct {n : ℕ} (A B : Square n R) :
    straightforward A B = A * B := by
  ext i j
  simp [straightforward, Matrix.mul_apply]

theorem scalar_multiplications (n : ℕ) :
    Fintype.card (Fin n × Fin n × Fin n) = n ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- The four quadrants of a square array, in row-major order. -/
structure Blocks (α : Type*) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

structure Sums (α : Type*) where
  s1 : α
  s2 : α
  s3 : α
  s4 : α
  s5 : α
  s6 : α
  s7 : α
  s8 : α
  s9 : α
  s10 : α
  deriving DecidableEq, Repr

structure Products (α : Type*) where
  p1 : α
  p2 : α
  p3 : α
  p4 : α
  p5 : α
  p6 : α
  p7 : α
  deriving DecidableEq, Repr

def sums (A B : Blocks R) : Sums R :=
  ⟨B.b - B.d, A.a + A.b, A.c + A.d, B.c - B.a, A.a + A.d,
   B.a + B.d, A.b - A.d, B.c + B.d, A.a - A.c, B.a + B.b⟩

/-- The arguments of each recursive product are fixed before the call. -/
def products (recMul : R → R → R) (A B : Blocks R) : Products R :=
  let s := sums A B
  ⟨recMul A.a s.s1, recMul s.s2 B.d, recMul s.s3 B.a, recMul A.d s.s4,
    recMul s.s5 s.s6, recMul s.s7 s.s8, recMul s.s9 s.s10⟩

def combine (P : Products R) : Blocks R :=
  ⟨P.p5 + P.p4 - P.p2 + P.p6, P.p1 + P.p2,
   P.p3 + P.p4, P.p5 + P.p1 - P.p3 - P.p7⟩

/-- Equations (4.11)–(4.14) use eight products. -/
def ordinary [Add α] (mul : α → α → α) (A B : Blocks α) : Blocks α :=
  ⟨mul A.a B.a + mul A.b B.c, mul A.a B.b + mul A.b B.d,
   mul A.c B.a + mul A.d B.c, mul A.c B.b + mul A.d B.d⟩

/-- All four reconstruction identities. No commutation of factors is used. -/
theorem seven_eq_eight (A B : Blocks R) :
    combine (products (· * ·) A B) = ordinary (· * ·) A B := by
  simp only [combine, products, sums, ordinary, Blocks.mk.injEq]
  constructor
  · noncomm_ring
  constructor
  · noncomm_ring
  constructor <;> noncomm_ring

/-- Exercise 4.2-1. The ten preparations, all seven products and the result. -/
theorem sample_trace :
    let A : Blocks ℤ := ⟨1,3,7,5⟩
    let B : Blocks ℤ := ⟨6,8,4,2⟩
    sums A B = ⟨6,4,12,-2,6,8,-2,6,-6,14⟩ ∧
    products (· * ·) A B = ⟨6,8,72,-10,48,-12,-84⟩ ∧
    combine (products (· * ·) A B) = ⟨18,14,62,66⟩ := by
  decide

section Blocks
variable {ι : Type*}

def split (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Blocks (Matrix ι ι R) :=
  ⟨A.toBlocks₁₁, A.toBlocks₁₂, A.toBlocks₂₁, A.toBlocks₂₂⟩

def join (A : Blocks (Matrix ι ι R)) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks A.a A.b A.c A.d

omit [Ring R] in
/-- Equation (4.9). -/
theorem join_split (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : join (split A) = A :=
  fromBlocks_toBlocks _

/-- Equation (4.10), with the standard four formulas. -/
theorem ordinary_correct [Fintype ι] (A B : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    join (ordinary (· * ·) (split A) (split B)) = A * B := by
  simp only [split, ordinary, join, ← fromBlocks_multiply, fromBlocks_toBlocks]

end Blocks

inductive Method
  | eight
  | seven
  deriving DecidableEq, Repr

def oneLevel {m : ℕ} (method : Method) (op : Square m R → Square m R → Square m R)
    (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  match method with
  | .eight => join (ordinary op (split A) (split B))
  | .seven => join (combine (products op (split A) (split B)))

theorem oneLevel_correct {m : ℕ} (method : Method) (op : Square m R → Square m R → Square m R)
    (h : ∀ X Y, op X Y = X * Y)
    (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    oneLevel method op A B = A * B := by
  rw [show op = (· * ·) from funext fun X => funext (h X)]
  cases method <;> simp only [oneLevel, seven_eq_eight, ordinary_correct]

/-- First the left half, then the right half of each index range. -/
def halves (d : ℕ) : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

/-- Exercise 4.2-2. At depth zero the only entry is a scalar. -/
def recursive (method : Method) :
    ∀ d : ℕ, Square (2^d) R → Square (2^d) R → Square (2^d) R
  | 0, A, B => Matrix.of fun i j => A i j * B i j
  | d+1, A, B =>
    let e := halves d
    let C := oneLevel method (recursive method d) (A.submatrix e e) (B.submatrix e e)
    C.submatrix e.symm e.symm

/-- Correctness simultaneously for both recursive programs, at every depth. -/
theorem recursive_correct (method : Method) (d : ℕ) (A B : Square (2 ^ d) R) :
    recursive method d A B = A * B := by
  induction d with
  | zero =>
    ext i j
    have hij : i = j := by apply Fin.ext; have h := i.isLt; have k := j.isLt; norm_num at h k; omega
    subst j
    have hi : i = 0 := by apply Fin.ext; have h := i.isLt; norm_num at h ⊢
    subst i
    simp [recursive, Matrix.mul_apply]
  | succ d ih =>
    rw [recursive]
    rw [oneLevel_correct _ _ ih, Matrix.submatrix_mul_equiv]
    ext i j
    simp

/-- Round up to the nearest power of two, using one as the empty case. -/
def paddedSize (n : ℕ) := 2 ^ Nat.clog 2 n

theorem paddedSize_bounds {n : ℕ} (hn : 0 < n) :
    n ≤ paddedSize n ∧ paddedSize n < 2 * n := by
  refine ⟨Nat.le_pow_clog (by decide) n, ?_⟩
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst n
    simp [paddedSize]
  · have hp := Nat.clog_pos (b := 2) (by decide) h
    have hl := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    have hs : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 := (Nat.succ_pred_eq_of_pos hp).symm
    rw [paddedSize, hs, pow_succ]
    omega

/-- Exercise 4.2-3. Entries outside the original square vanish. -/
def pad {n m : ℕ} (A : Square n R) : Square m R :=
  Matrix.of fun i j =>
    if h : i.val < n ∧ j.val < n then A ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else 0

theorem crop_product {n m : ℕ} (h : n ≤ m) (A B : Square n R) :
    ((pad A : Square m R) * pad B).submatrix (Fin.castLE h) (Fin.castLE h) = A * B := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro l hl
    have hln : ¬ l.val < n := fun p => hl ⟨⟨l.val,p⟩, Fin.ext rfl⟩
    simp [pad, hln]
  · intro l
    simp [pad, Fin.isLt]

def multiply {n : ℕ} (A B : Square n R) : Square n R :=
  let h := Nat.le_pow_clog (by decide : 1 < 2) n
  (recursive .seven (Nat.clog 2 n) (pad A) (pad B)).submatrix (Fin.castLE h) (Fin.castLE h)

/-- Arbitrary square sizes, including zero, with padding and cropping. -/
theorem multiply_correct {n : ℕ} (A B : Square n R) : multiply A B = A * B := by
  unfold multiply
  rw [recursive_correct]
  exact crop_product _ _ _

/-! ## Rectangular matrices and complex multiplication -/

section Rectangle
variable {k n : ℕ}

/-- Exercise 4.2-6. A tall and a wide matrix produce a k by k array of square
products. Rows and columns of the result are indexed by a block and an offset. -/
def tallWide (A : Matrix (Fin k × Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin k × Fin n) R) : Matrix (Fin k × Fin n) (Fin k × Fin n) R :=
  Matrix.of fun i j =>
    multiply (A.submatrix (Prod.mk i.1) id) (B.submatrix id (Prod.mk j.1)) i.2 j.2

theorem tallWide_correct (A : Matrix (Fin k × Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin k × Fin n) R) : tallWide A B = A * B := by
  ext i j
  simp [tallWide, multiply_correct, Matrix.mul_apply]

/-- With the order reversed the k square products must be accumulated. -/
def wideTall (B : Matrix (Fin n) (Fin k × Fin n) R)
    (A : Matrix (Fin k × Fin n) (Fin n) R) : Square n R :=
  ∑ t : Fin k, multiply (B.submatrix id (Prod.mk t)) (A.submatrix (Prod.mk t) id)

theorem wideTall_correct (B : Matrix (Fin n) (Fin k × Fin n) R)
    (A : Matrix (Fin k × Fin n) (Fin n) R) : wideTall B A = B * A := by
  ext i j
  simp only [wideTall, Matrix.sum_apply, multiply_correct, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq, Fintype.sum_prod_type]

end Rectangle

/-- Exercise 4.2-7. The result is a pair of real and imaginary components. -/
def complexThree (a b c d : R) : R × R :=
  let p := a * c
  let q := b * d
  let r := (a + b) * (c + d)
  (p - q, r - p - q)

theorem complexThree_correct (a b c d : R) :
    complexThree a b c d = (a*c - b*d, a*d + b*c) := by
  apply Prod.ext
  · rfl
  · simp only [complexThree]
    noncomm_ring

/-! ## Scalar arithmetic counts

Costs count the scalar operations of the algorithmic schedule, evaluating
each named intermediate once and treating index views as free. A scalar
product costs one. Each matrix addition or subtraction costs one operation
per entry. -/

def calls : Method → ℕ
  | .eight => 8
  | .seven => 7

def blockAdds : Method → ℕ
  | .eight => 4
  | .seven => 10 + 8

/-- Equations (4.15)–(4.18), parametrized by exponent d for side 2^d. -/
def work (m : Method) : ℕ → ℕ
  | 0 => 1
  | d+1 => calls m * work m d + blockAdds m * (2^d)^2

theorem work_eight (d : ℕ) : work .eight d + 4^d = 2 * 8^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [work, ← pow_mul, mul_comm d 2, pow_mul]
    norm_num [calls, blockAdds, pow_succ]
    linarith

theorem work_seven (d : ℕ) : work .seven d + 6 * 4^d = 7 * 7^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [work, ← pow_mul, mul_comm d 2, pow_mul]
    norm_num [calls, blockAdds, pow_succ]
    linarith

theorem work_bounds (m : Method) (d : ℕ) :
    calls m ^ d ≤ work m d ∧ work m d ≤ calls m * calls m ^ d := by
  cases m with
  | eight =>
    have h := work_eight d
    have hn := Nat.zero_le (4^d)
    have le := Nat.pow_le_pow_left (by decide : 4 ≤ 8) d
    simp only [calls]
    omega
  | seven =>
    have h := work_seven d
    have le := Nat.pow_le_pow_left (by decide : 4 ≤ 7) d
    simp only [calls]
    omega

/-- Rectangular block counts, accumulating the reverse product from zero. -/
def tallWideWork (k n : ℕ) := k^2 * work .seven (Nat.clog 2 n)
def wideTallWork (k n : ℕ) := k * work .seven (Nat.clog 2 n) + k * n^2

theorem rectangular_counts (k n : ℕ) :
    tallWideWork k n = Fintype.card (Fin k × Fin k) * work .seven (Nat.clog 2 n) ∧
    wideTallWork k n = Fintype.card (Fin k) * (work .seven (Nat.clog 2 n) + n^2) := by
  simp [tallWideWork, wideTallWork, sq, mul_add]

end CLRS.Divide.Strassen
