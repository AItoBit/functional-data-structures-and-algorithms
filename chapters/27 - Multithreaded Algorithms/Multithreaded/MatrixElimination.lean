import Multithreaded.MatrixRectangular
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Rat.Defs

namespace CLRS.Multithreaded.MatrixElimination

abbrev Mat (R : Type) := ℕ → ℕ → R
abbrev Vec (R : Type) := ℕ → R

def replace (a : Vec R) (i : ℕ) (x : R) : Vec R :=
  fun j => if i = j then x else a j

def dot [AddMonoid R] [Mul R] (l : Mat R) (y : Vec R) (i : ℕ) : R :=
  CLRS.Multithreaded.Matrix.reduce ((List.range i).map fun j => l i j * y j)

/-- Each strict-lower inner product is an independent balanced reduction.
The row assignments themselves are in dependency order. -/
def solveLower [Field R] (l : Mat R) (b : Vec R) : ℕ → Vec R
  | 0 => fun _ => 0
  | k+1 =>
    let y := solveLower l b k
    replace y k ((b k - dot l y k) / l k k)

theorem dot_congr [AddMonoid R] [Mul R] (l : Mat R) (a b : Vec R)
    (i : ℕ) (same : ∀ j < i, a j = b j) :
    dot l a i = dot l b i := by
  unfold dot
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [same j (List.mem_range.mp hj)]

theorem solveLower_step [Field R] (l : Mat R) (b : Vec R)
    (n i : ℕ) (h : i < n) :
    solveLower l b n i = (b i - dot l (solveLower l b n) i) / l i i := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases id : i = k
    · subst i
      have dotEq : dot l (solveLower l b (k+1)) k = dot l (solveLower l b k) k :=
        dot_congr l _ _ _ (fun j hj => by simp [solveLower,replace,show k ≠ j by omega])
      rw [dotEq]
      simp [solveLower,replace]
    · have lt : i < k := by omega
      have dotEq : dot l (solveLower l b (k+1)) i = dot l (solveLower l b k) i :=
        dot_congr l _ _ _ (fun j hj => by simp [solveLower,replace,show k ≠ j by omega])
      rw [dotEq]
      simpa only [solveLower,replace,if_neg (Ne.symm id)] using ih i lt

def mirror (n i : ℕ) := n-1-i

theorem mirror_lt (n i : ℕ) (h : i < n) : mirror n i < n := by unfold mirror; omega
theorem mirror_mirror (n i : ℕ) (h : i < n) : mirror n (mirror n i) = i := by
  unfold mirror
  omega

def solveUpper [Field R] (u : Mat R) (b : Vec R) (n : ℕ) : Vec R :=
  fun i => solveLower (fun a c => u (mirror n a) (mirror n c))
    (fun a => b (mirror n a)) n (mirror n i)

theorem solveUpper_step [Field R] (u : Mat R) (b : Vec R) (n i : ℕ) (h : i < n) :
    solveUpper u b n i =
      (b i - CLRS.Multithreaded.Matrix.reduce ((List.range (mirror n i)).map
        fun j => u i (mirror n j) * solveUpper u b n (mirror n j))) / u i i := by
  have hm := mirror_lt n i h
  have eq := solveLower_step (fun a c => u (mirror n a) (mirror n c))
    (fun a => b (mirror n a)) n (mirror n i) hm
  change solveUpper u b n i = _ at eq
  rw [eq]
  simp only [mirror_mirror n i h,dot]
  congr 3
  apply List.map_congr_left
  intro j hj
  have hjn : j < n := (List.mem_range.mp hj).trans hm
  simp [solveUpper,mirror_mirror n j hjn]

def lupSolve [Field R] (l u : Mat R) (permutation : ℕ → ℕ) (b : Vec R) (n : ℕ) : Vec R :=
  solveUpper u (solveLower l (fun i => b (permutation i)) n) n

def eliminate [Field R] (a : Mat R) (k : ℕ) : Mat R :=
  fun i j => if k < i then
    if j = k then a i k / a k k else
    if k < j then a i j - (a i k / a k k)*a k j else a i j
  else a i j

theorem eliminate_row [Field R] (a : Mat R) (i k : ℕ) (hik : k < i)
    (pivot : a k k ≠ 0) :
    a i k - eliminate a k i k * a k k = 0 := by
  simp [eliminate,hik,div_mul_cancel₀ _ pivot]

theorem eliminate_trailing [Field R] (a : Mat R) (i j k : ℕ) (hi : k < i) (hj : k < j) :
    eliminate a k i j + eliminate a k i k * a k j = a i j := by
  simp [eliminate,hi,hj,show j ≠ k by omega]

def exchange (a : Mat R) (k p : ℕ) : Mat R :=
  fun i j => if i = k then a p j else if i = p then a k j else a i j

def exchangeOrder (a : ℕ → ℕ) (k p : ℕ) : ℕ → ℕ :=
  fun i => if i = k then a p else if i = p then a k else a i

/-- Select a largest magnitude pivot by a balanced reduction of indexed
candidates. Ties use the smaller index, so the result is deterministic. -/
def better (a : Mat Rat) (k i j : ℕ) : ℕ :=
  if |a i k| > |a j k| then i else if |a i k| < |a j k| then j else min i j

def pivotReduce (pick : ℕ → ℕ → ℕ) (rows : List ℕ) : Option ℕ :=
  match _h : rows with
  | [] => none
  | [i] => some i
  | i::j::js =>
    let m := (i::j::js).length/2
    (pivotReduce pick ((i::j::js).take m)).bind fun x =>
      (pivotReduce pick ((i::j::js).drop m)).map (pick x)
termination_by rows.length
decreasing_by
  all_goals simp_all [List.length_take,List.length_drop]
  all_goals omega

def lupStage (n : ℕ) (s : Mat Rat × (ℕ → ℕ)) (k : ℕ) : Option (Mat Rat × (ℕ → ℕ)) := do
  let p ← pivotReduce (better s.1 k) ((List.range n).drop k)
  if s.1 p k = 0 then none
  else some (eliminate (exchange s.1 k p) k,exchangeOrder s.2 k p)

def lup (a : Mat Rat) (n : ℕ) : Option (Mat Rat × (ℕ → ℕ)) :=
  (List.range n).foldlM (lupStage n) (a,id)

def lu [Field R] [DecidableEq R] (a : Mat R) (n : ℕ) : Option (Mat R) :=
  (List.range n).foldlM
    (fun t k => if t k k = 0 then none else some (eliminate t k)) a

def lower [Zero R] [One R] (a : Mat R) : Mat R :=
  fun i j => if i = j then 1 else if j < i then a i j else 0
def upper [Zero R] (a : Mat R) : Mat R :=
  fun i j => if i ≤ j then a i j else 0

def substitutionWork : ℕ → ℕ
  | 0 => 0
  | k+1 => substitutionWork k + (k+1)

theorem substitution_work (k : ℕ) : 2*substitutionWork k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      _ = 2*substitutionWork k + 2*(k+1) := by simp [substitutionWork,Nat.mul_add]
      _ = _ := by rw [ih]; ring

/-- Counting outer pivot phases, worst-case balanced reductions and
parallel rectangular updates per phase. -/
def eliminationBudget (n : ℕ) : ℕ × ℕ := (3*n^3,n*(6*Nat.clog 2 n+5))
def solveBudget (n : ℕ) : ℕ × ℕ := (4*substitutionWork n,2*n*(Nat.clog 2 n+2))

end CLRS.Multithreaded.MatrixElimination
