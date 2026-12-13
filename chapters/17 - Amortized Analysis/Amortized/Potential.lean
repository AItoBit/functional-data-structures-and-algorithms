import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Order.Basic

namespace CLRS.Amortized

def total (step : S → O → S × ℕ) : S → List O → S × ℕ
  | s, [] => (s,0)
  | s, o :: os =>
    let next := step s o
    let rest := total step next.1 os
    (rest.1, next.2 + rest.2)

def charge (φ : S → ℤ) (step : S → O → S × ℕ) (s : S) (o : O) :=
  ((step s o).2 : ℤ) + φ (step s o).1 - φ s

def accounting (φ : S → ℤ) (step : S → O → S × ℕ) : S → List O → ℤ
  | _, [] => 0
  | s, o :: os => charge φ step s o + accounting φ step (step s o).1 os

theorem telescoping (φ : S → ℤ) (step : S → O → S × ℕ) (s : S) (ops : List O) :
    accounting φ step s ops = ((total step s ops).2 : ℤ) + φ (total step s ops).1 - φ s := by
  induction ops generalizing s with
  | nil => simp [accounting,total]
  | cons o os ih =>
    simp only [accounting,charge,ih,total,Int.natCast_add]
    omega

theorem normalize_charge (φ : S → ℤ) (step : S → O → S × ℕ) (s0 s : S) (o : O) :
    charge (fun t => φ t - φ s0) step s o = charge φ step s o := by
  unfold charge
  dsimp only
  omega

theorem normalize_potential (φ : S → ℤ) (s0 : S) (h : ∀ s, φ s0 ≤ φ s) :
    (φ s0 - φ s0 = 0) ∧ ∀ s, 0 ≤ φ s - φ s0 :=
  ⟨Int.sub_self _,fun s => Int.sub_nonneg.mpr (h s)⟩

theorem bounded_accounting (φ : S → ℤ) (step : S → O → S × ℕ) (C : ℕ)
    (bound : ∀ s o, charge φ step s o ≤ C) (s : S) (ops : List O) :
    accounting φ step s ops ≤ (C : ℤ) * ops.length := by
  induction ops generalizing s with
  | nil => simp [accounting]
  | cons o os ih =>
    have h := Int.add_le_add (bound s o) (ih (step s o).1)
    simpa [accounting,Int.mul_add,Int.add_comm] using h

theorem bounded_work (φ : S → ℤ) (step : S → O → S × ℕ) (C : ℕ)
    (bound : ∀ s o, charge φ step s o ≤ C) (s : S) (ops : List O)
    (credit : φ s ≤ φ (total step s ops).1) :
    (total step s ops).2 ≤ C * ops.length := by
  have b := bounded_accounting φ step C bound s ops
  rw [telescoping] at b
  omega

end CLRS.Amortized
