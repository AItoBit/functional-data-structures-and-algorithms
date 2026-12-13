import Mathlib.Algebra.Order.Ring.Nat

/-! CLRS Chapter 2, Problem 2-3: Horner's rule. -/

namespace CLRS.GettingStarted

universe u
variable {R : Type u} [CommSemiring R]

/-- Evaluate every monomial at its original exponent, starting from degree i. -/
def polynomialFrom (x : R) (i : Nat) : List R → R
  | [] => 0
  | a :: as => a * x ^ i + polynomialFrom x (i + 1) as

def polynomialEval (x : R) (coefficients : List R) : R :=
  polynomialFrom x 0 coefficients

/-- Descending loop, represented by a fold over the reversed coefficient list. -/
def hornerLoop (x seed : R) (coefficients : List R) : R :=
  coefficients.reverse.foldl (fun y a => a + x * y) seed

@[simp] theorem hornerLoop_nil (x seed : R) : hornerLoop x seed [] = seed := rfl

private theorem hornerLoop_cons (x seed a : R) (as : List R) :
    hornerLoop x seed (a :: as) = a + x * hornerLoop x seed as := by
  simp [hornerLoop, List.reverse_cons, List.foldl_append]

theorem polynomialFrom_eq (x : R) (coefficients : List R) (i : Nat) :
    polynomialFrom x i coefficients = x ^ i * hornerLoop x 0 coefficients := by
  induction coefficients generalizing i with
  | nil => simp [polynomialFrom]
  | cons a as ih =>
    rw [polynomialFrom, ih, hornerLoop_cons, pow_succ, mul_add, mul_assoc, mul_comm a]

/-- At the next descending-loop iteration, the accumulator evaluates the
already processed suffix from exponent zero. -/
theorem horner_suffix_invariant (x : R) (processed : List R) :
    hornerLoop x 0 processed = polynomialEval x processed := by
  simp [polynomialEval, polynomialFrom_eq]

theorem hornerLoop_append (x seed : R) (remaining processed : List R) :
    hornerLoop x seed (remaining ++ processed) =
      hornerLoop x (hornerLoop x seed processed) remaining := by
  simp [hornerLoop, List.reverse_append, List.foldl_append]

theorem horner_at_iteration (x : R) (coefficients : List R) (i : Nat) :
    hornerLoop x 0 coefficients =
      hornerLoop x (polynomialEval x (coefficients.drop (i + 1)))
        (coefficients.take (i + 1)) := by
  conv_lhs => rw [← List.take_append_drop (i + 1) coefficients]
  rw [hornerLoop_append, horner_suffix_invariant]

def horner (x : R) (coefficients : List R) : R := hornerLoop x 0 coefficients

theorem horner_correct (x : R) (coefficients : List R) :
    horner x coefficients = polynomialEval x coefficients :=
  horner_suffix_invariant x coefficients

/-- The naive procedure explicitly recomputes each power by repeated multiplication. -/
def repeatedPower (x : R) : Nat → R
  | 0 => 1
  | n + 1 => repeatedPower x n * x

theorem repeatedPower_eq (x : R) (n : Nat) : repeatedPower x n = x ^ n := by
  induction n with
  | zero => simp [repeatedPower]
  | succ n ih => simp [repeatedPower, ih, pow_succ]

def naiveEvalFrom (x : R) (i : Nat) : List R → R
  | [] => 0
  | a :: as => a * repeatedPower x i + naiveEvalFrom x (i + 1) as

def naiveEval (x : R) (coefficients : List R) : R := naiveEvalFrom x 0 coefficients

theorem naiveEvalFrom_eq (x : R) (i : Nat) (cs : List R) :
    naiveEvalFrom x i cs = polynomialFrom x i cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons a as ih => simp [naiveEvalFrom, polynomialFrom, repeatedPower_eq, ih]

theorem naiveEval_correct (x : R) (coefficients : List R) :
    naiveEval x coefficients = polynomialEval x coefficients :=
  naiveEvalFrom_eq x 0 coefficients

/-- Unit cost for each addition and multiplication. -/
def hornerOps : Nat → Nat
  | 0 => 0
  | count + 1 => 2 + hornerOps count

theorem hornerOps_exact (count : Nat) : hornerOps count = 2 * count := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [hornerOps, ih, Nat.mul_add]; omega

/-- Starting at exponent i, each term spends i multiplications forming the
power and one multiplication and addition for the term. -/
def naiveOpsFrom (i : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => i + 2 + naiveOpsFrom (i + 1) count

def naiveOps (count : Nat) : Nat := naiveOpsFrom 0 count

theorem naiveOpsFrom_double (i count : Nat) :
    2 * naiveOpsFrom i count = count * (2 * i + count + 3) := by
  induction count generalizing i with
  | zero => simp [naiveOpsFrom]
  | succ count ih =>
    simp only [naiveOpsFrom, Nat.mul_add, Nat.add_mul, Nat.succ_eq_add_one,
      Nat.mul_one, Nat.one_mul] at ih ⊢
    have h := ih (i + 1)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm count] at h ⊢
    omega

theorem naiveOps_exact (count : Nat) : naiveOps count = count * (count + 3) / 2 := by
  have h := naiveOpsFrom_double 0 count
  simp only [Nat.mul_zero, Nat.zero_add] at h
  unfold naiveOps
  omega

/-- Both sides of the quadratic growth claim, for at least one coefficient. -/
theorem naiveOps_quadratic (count : Nat) (h : 0 < count) :
    count ^ 2 ≤ 2 * naiveOps count ∧ naiveOps count ≤ 2 * count ^ 2 := by
  have he := naiveOpsFrom_double 0 count
  change 2 * naiveOps count = _ at he
  rw [pow_two]
  have hlo := Nat.mul_le_mul_left count (show count ≤ 2 * 0 + count + 3 by omega)
  have hhi := Nat.mul_le_mul_left count (show 2 * 0 + count + 3 ≤ 4 * count by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_add] at he hlo hhi
  rw [← Nat.mul_assoc, Nat.mul_comm count 4, Nat.mul_assoc] at hhi
  omega

end CLRS.GettingStarted
