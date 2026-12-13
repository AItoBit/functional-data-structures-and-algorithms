import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi

/-! # Independent repeated trials

A draw has finite support. Its decoder returns a value or requests a retry.
We count finite, disjoint first-success traces. The resulting infinite sums
carry convergence proofs, including when a single trial always succeeds. -/

namespace CLRS.Prob.Retry
open Finset
variable {Ω α : Type*}

/-- Read as many independent draws as are available. A successful answer
records the number of failed attempts before it. -/
def run (decode : Ω → Option α) : (n : ℕ) → (Fin n → Ω) → Option (ℕ × α)
  | 0, _ => none
  | n+1, w =>
    match decode (w 0) with
    | some a => some (0,a)
    | none => (run decode n (fun i => w i.succ)).map fun p => (p.1+1,p.2)

variable [Fintype Ω] [DecidableEq α]
noncomputable section

/-- Single-draw probability, including the rejection outcome. -/
def mass (p : Ω → ℝ) (d : Ω → Option α) (a : Option α) :=
  ∑ w, if d w = a then p w else 0

def first (p : Ω → ℝ) (d : Ω → Option α) (a : α) (n : ℕ) :=
  ∑ w : Fin (n+1) → Ω, if run d (n+1) w = some (n,a) then ∏ i, p (w i) else 0

variable (p : Ω → ℝ) (d : Ω → Option α)

theorem first_law (a : α) (n : ℕ) :
    first p d a n = mass p d none ^ n * mass p d (some a) := by
  induction n with
  | zero =>
    let e := Fin.consEquiv (fun _ : Fin 1 => Ω)
    unfold first
    rw [← e.sum_comp, Fintype.sum_prod_type, pow_zero, one_mul]
    unfold mass
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_unique]
    simp only [run, Fin.prod_univ_succ, Fintype.prod_empty, mul_one]
    change (if (match d x with
      | some z => some (0,z)
      | none => (none : Option (ℕ × α)).map fun q => (q.1+1,q.2)) =
        some (0,a) then p x else 0) = _
    cases d x <;> simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih]
    let e := Fin.consEquiv (fun _ : Fin (n+2) => Ω)
    unfold first
    rw [← e.sum_comp, Fintype.sum_prod_type]
    unfold mass
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change (if run d (n+2) (Fin.cons x w) = some (n+1,a)
      then ∏ i, p ((Fin.cons x w : Fin (n+2) → Ω) i) else 0) = _
    rw [run, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    cases d x with
    | some v => simp
    | none =>
      cases run d (n+1) w with
      | none => simp
      | some z => rcases z with ⟨m,b⟩; simp [Prod.mk.injEq]

variable [Fintype α]

theorem total (hp : ∑ w, p w = 1) :
    mass p d none + ∑ a, mass p d (some a) = 1 := by
  rw [← Fintype.sum_option (mass p d)]
  unfold mass
  rw [sum_comm]
  simpa using hp

omit [Fintype α] in
/-- Total probability of returning each output. -/
theorem output (hr : 0 ≤ mass p d none) (hl : mass p d none < 1) (a : α) :
    HasSum (first p d a) (mass p d (some a) / (1 - mass p d none)) := by
  rw [div_eq_inv_mul]
  exact ((hasSum_geometric_of_lt_one hr hl).mul_right _).congr_fun (first_law p d a)

theorem first_any (hp : ∑ w, p w = 1) (n : ℕ) :
    (∑ a, first p d a n) = mass p d none ^ n * (1 - mass p d none) := by
  have h := total p d hp
  simp only [first_law, ← mul_sum]
  rw [show 1 - mass p d none = ∑ a, mass p d (some a) by linarith]

/-- First-success events exhaust mass one. -/
theorem terminates (hp : ∑ w, p w = 1)
    (hr : 0 ≤ mass p d none) (hl : mass p d none < 1) :
    HasSum (fun n => ∑ a, first p d a n) 1 := by
  convert ((hasSum_geometric_of_lt_one hr hl).mul_right (1 - mass p d none)).congr_fun
    (first_any p d hp) using 1
  exact (inv_mul_cancel₀ (sub_pos.mpr hl).ne').symm

/-- Exact expected number of elementary calls when each trial costs k. -/
theorem cost (hp : ∑ w, p w = 1)
    (hr : 0 ≤ mass p d none) (hl : mass p d none < 1) (k : ℕ) :
    HasSum (fun n : ℕ => (k:ℝ) * (n+1) * ∑ a, first p d a n)
      (k / (1 - mass p d none)) := by
  let r := mass p d none
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr]; exact hl)
  have h₂ := hasSum_geometric_of_lt_one hr hl
  have h := ((h₁.add h₂).mul_right (1-r)).mul_left (k:ℝ)
  have ne : 1 - r ≠ 0 := (sub_pos.mpr hl).ne'
  rw [show (k:ℝ) / (1-mass p d none) =
      k * ((r/(1-r)^2 + (1-r)⁻¹) * (1-r)) by change (k:ℝ)/(1-r) = _; field_simp; ring]
  apply h.congr_fun
  intro n
  rw [first_any p d hp]
  change (k:ℝ)*(n+1)*(r^n*(1-r)) = k * ((n*r^n + r^n) * (1-r))
  ring
end
end CLRS.Prob.Retry
