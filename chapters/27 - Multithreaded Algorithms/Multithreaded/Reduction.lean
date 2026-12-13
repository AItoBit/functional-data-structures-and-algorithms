import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Basic

namespace CLRS.Multithreaded.Reduction

inductive Tree (α : Type)
  | empty
  | leaf (value : α)
  | fork (left right : Tree α)
  deriving Repr

def build (load : ℕ → α) (start : ℕ) (n : ℕ) : Tree α :=
  if h : 1 < n then
    .fork (build load start (n/2)) (build load (start+n/2) (n-n/2))
  else if n = 0 then .empty else .leaf (load start)
termination_by n
decreasing_by all_goals omega

def leaves : Tree α → List α
  | .empty => []
  | .leaf x => [x]
  | .fork a b => leaves a ++ leaves b

def span : Tree α → ℕ
  | .empty | .leaf _ => 0
  | .fork a b => max (span a) (span b)+1

def forks : Tree α → ℕ
  | .empty | .leaf _ => 0
  | .fork a b => 1+forks a+forks b

def sequence (load : ℕ → α) (start n : ℕ) : List α :=
  (List.range' start n).map load

theorem leaf_order (load : ℕ → α) (start n : ℕ) :
    leaves (build load start n) = sequence load start n := by
  rw [build]
  split
  · rw [leaves,leaf_order load start (n/2),leaf_order load (start+n/2) (n-n/2)]
    unfold sequence
    rw [← List.map_append, List.range'_append_1]
    congr
    omega
  · rename_i h
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl | rfl <;> simp [leaves,sequence,List.range']
termination_by n
decreasing_by all_goals omega

theorem fork_count (load : ℕ → α) (start n : ℕ) :
    forks (build load start n) = n-1 := by
  rw [build]
  split
  · rw [forks,fork_count load start (n/2),fork_count load (start+n/2) (n-n/2)]
    omega
  · rename_i h
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl | rfl <;> simp [forks]
termination_by n
decreasing_by all_goals omega

theorem span_bound_pow (load : ℕ → α) (start n h : ℕ) (size : n ≤ 2^h) :
    span (build load start n) ≤ h := by
  induction h generalizing n start with
  | zero =>
    have small : n ≤ 1 := size
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl | rfl <;> simp [build,span]
  | succ h ih =>
    rw [build]
    split
    · have nb : n ≤ 2^h * 2 := by simpa [Nat.pow_succ] using size
      have l := ih start (n/2) (by omega)
      have r := ih (start+n/2) (n-n/2) (by omega)
      exact Nat.succ_le_succ (max_le l r)
    · split <;> simp [span]

theorem span_log (load : ℕ → α) (start n : ℕ) :
    span (build load start n) ≤ Nat.clog 2 n :=
  span_bound_pow load start n _ (Nat.le_pow_clog (by decide) _)

section Scan

variable {α : Type} [Monoid α]

/-- Upsweep stores the reduction at each fork. -/
inductive Summary (α : Type)
  | empty
  | leaf (x : α)
  | fork (total : α) (left right : Summary α)

def Summary.total : Summary α → α
  | .empty => 1
  | .leaf x => x
  | .fork x _ _ => x

def upsweep : Tree α → Summary α
  | .empty => .empty
  | .leaf x => .leaf x
  | .fork l r =>
    let a := upsweep l
    let b := upsweep r
    .fork (a.total*b.total) a b

def downsweep (pre : α) : Summary α → List α
  | .empty => []
  | .leaf x => [pre*x]
  | .fork _ a b => downsweep pre a ++ downsweep (pre*a.total) b

def serial (pre : α) : List α → List α
  | [] => []
  | x :: xs => (pre*x) :: serial (pre*x) xs

theorem serial_append (p : α) (xs ys : List α) :
    serial p (xs ++ ys) = serial p xs ++ serial (p*xs.prod) ys := by
  induction xs generalizing p with
  | nil => simp [serial]
  | cons x xs ih => simp [serial,ih,mul_assoc]

theorem upsweep_correct (t : Tree α) : (upsweep t).total = (leaves t).prod := by
  induction t with
  | empty => rfl
  | leaf x => simp [upsweep,Summary.total,leaves]
  | fork l r il ir =>
    change (upsweep l).total * (upsweep r).total = (leaves l ++ leaves r).prod
    rw [il,ir,List.prod_append]

theorem downsweep_correct (p : α) (t : Tree α) :
    downsweep p (upsweep t) = serial p (leaves t) := by
  induction t generalizing p with
  | empty => rfl
  | leaf => simp [serial,downsweep,upsweep,leaves]
  | fork l r il ir => simp [downsweep,upsweep,leaves,il,ir,serial_append,upsweep_correct]

def prefixScan (load : ℕ → α) (n : ℕ) : List α :=
  downsweep 1 (upsweep (build load 0 n))

theorem prefixScan_correct (load : ℕ → α) (n : ℕ) :
    prefixScan load n = serial 1 (sequence load 0 n) := by
  simp [prefixScan,downsweep_correct,leaf_order]

/-- P-SCAN-1 reduces each prefix independently. -/
def scanOne (load : ℕ → α) (n : ℕ) : List α :=
  (List.range' 1 n).map fun k => (upsweep (build load 0 k)).total

theorem serial_mul (p q : α) (xs : List α) :
    serial (p*q) xs = (serial q xs).map (p*·) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp [serial,mul_assoc,ih]

/-- P-SCAN-2 scans each half then offsets the right half by the left total. -/
def scanTwo : Tree α → α × List α
  | .empty => (1,[])
  | .leaf x => (x,[x])
  | .fork l r =>
    let a := scanTwo l
    let b := scanTwo r
    (a.1*b.1,a.2++b.2.map (a.1*·))

theorem scanTwo_correct (t : Tree α) :
    scanTwo t = ((leaves t).prod,serial 1 (leaves t)) := by
  induction t with
  | empty => rfl
  | leaf => simp [scanTwo,serial,leaves]
  | fork l r il ir =>
    simp only [scanTwo, il, ir, leaves, List.prod_append, serial_append, one_mul]
    have h := serial_mul (leaves l).prod 1 (leaves r)
    simpa using h.symm

end Scan

/-- Count one fork, leaf, and reconciliation operation at their modeled
unit costs; input reads and output writes use distinct indexed slots. -/
def scanBudget (load : ℕ → α) (n : ℕ) : ℕ × ℕ :=
  (2*forks (build load 0 n)+2*n, 2*span (build load 0 n)+1)

theorem scan_budget (load : ℕ → α) (n : ℕ) :
    (scanBudget load n).1 ≤ 4*n ∧ (scanBudget load n).2 ≤ 2*Nat.clog 2 n+1 := by
  have work := fork_count load 0 n
  have dep := span_log load 0 n
  simp only [scanBudget,work]
  omega

end CLRS.Multithreaded.Reduction
