import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Int

namespace CLRS.Multithreaded.MatrixFloyd

abbrev Dist := Option ℤ
abbrev Mat (n : ℕ) := Fin n → Fin n → Dist

/-- None is the infinite distance of an absent route. -/
def plus : Dist → Dist → Dist
  | some a, some b => some (a+b)
  | _, _ => none

def least : Dist → Dist → Dist
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def initial (w : Mat n) : Mat n :=
  fun i j => if i = j then least (some 0) (w i j) else w i j

/-- All cells in one pivot layer read the previous layer. -/
def pivot (old : Mat n) (k : Fin n) : Mat n :=
  fun i j => least (old i j) (plus (old i k) (old k j))

def run (w : Mat n) : Mat n := (List.finRange n).foldl pivot (initial w)

def writeCell (a : Mat n) (i j : Fin n) (x : Dist) : Mat n :=
  fun u v => if u = i ∧ v = j then x else a u v

def updateCell (a : Mat n) (k : Fin n) (ij : Fin n × Fin n) : Mat n :=
  writeCell a ij.1 ij.2 (pivot a k ij.1 ij.2)

def cells (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map fun j => (i,j))

theorem mem_cells (p : Fin n × Fin n) : p ∈ cells n := by
  obtain ⟨i,j⟩ := p
  simp [cells]

theorem pivot_row {old : Mat n} {k : Fin n} (zero : old k k = some 0) (j : Fin n) :
    pivot old k k j = old k j := by
  cases h : old k j <;> simp [pivot,zero,plus,least,h]

theorem pivot_col {old : Mat n} {k : Fin n} (zero : old k k = some 0) (i : Fin n) :
    pivot old k i k = old i k := by
  cases h : old i k <;> simp [pivot,zero,plus,least,h]

theorem update_row {a : Mat n} {k : Fin n} (zero : a k k = some 0)
    (ij : Fin n × Fin n) (j : Fin n) : updateCell a k ij k j = a k j := by
  by_cases h : k = ij.1 ∧ j = ij.2
  · obtain ⟨rfl,rfl⟩ := h
    simp [updateCell,writeCell,pivot_row zero]
  · simp [updateCell,writeCell,h]

theorem update_col {a : Mat n} {k : Fin n} (zero : a k k = some 0)
    (ij : Fin n × Fin n) (i : Fin n) : updateCell a k ij i k = a i k := by
  by_cases h : i = ij.1 ∧ k = ij.2
  · obtain ⟨rfl,rfl⟩ := h
    simp [updateCell,writeCell,pivot_col zero]
  · simp [updateCell,writeCell,h]

theorem least_idempotent (a b : Dist) : least (least a b) b = least a b := by
  cases a <;> cases b <;> simp [least,min_assoc]

/-- At a zero pivot diagonal, arbitrary cell-update order yields the
same layer as the parallel snapshot. Repeated entries are harmless. -/
theorem serial_cells (old : Mat n) (k : Fin n) (zero : old k k = some 0)
    (ps : List (Fin n × Fin n)) (i j : Fin n) :
    ps.foldl (fun a ij => updateCell a k ij) old i j =
      if (i,j) ∈ ps then pivot old k i j else old i j := by
  induction ps generalizing old with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih _ (update_row zero p k |>.trans zero)]
    have equiv : pivot (updateCell old k p) k i j = pivot old k i j := by
      unfold pivot
      rw [update_col zero,update_row zero]
      by_cases h : i = p.1 ∧ j = p.2
      · obtain ⟨rfl,rfl⟩ := h
        simp [updateCell,writeCell,pivot,least_idempotent]
      · simp [updateCell,writeCell,h]
    by_cases h : (i,j) ∈ ps
    · simp [h,equiv]
    · simp only [h,if_false,List.mem_cons,false_or]
      obtain ⟨u,v⟩ := p
      by_cases eq : i = u ∧ j = v
      · obtain ⟨rfl,rfl⟩ := eq
        simp [updateCell,writeCell]
      · simp [updateCell,writeCell,eq]

theorem serial_pivot (old : Mat n) (k : Fin n) (zero : old k k = some 0) :
    (cells n).foldl (fun a ij => updateCell a k ij) old = pivot old k := by
  funext i j
  simp [serial_cells old k zero,mem_cells]

def work (n : ℕ) := n*n*n
def span (n : ℕ) := n*(2*Nat.clog 2 n+1)

theorem cells_length (n : ℕ) : (cells n).length = n*n := by
  have count (xs : List (Fin n)) :
      (xs.flatMap fun i => (List.finRange n).map fun j => (i,j)).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [cells,count]

theorem work_exact (n : ℕ) : (List.finRange n).length * (cells n).length = work n := by
  simp [cells_length,work,Nat.mul_assoc]

end CLRS.Multithreaded.MatrixFloyd
