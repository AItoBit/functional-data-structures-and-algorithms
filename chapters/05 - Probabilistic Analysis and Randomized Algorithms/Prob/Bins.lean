import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp

/-! # §5.4.2. Independent tosses, occupancy counts and the harmonic sum

A tape of length t ranges over all n^t words with equal weights. This
finite model also supplies the truncations of the unbounded stopping times
in Search. -/

open Finset Filter Topology
namespace CLRS.Prob.Bins
noncomputable section
variable {n : ℕ}

def mean (t : ℕ) (f : List (Fin n) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ t * ∑ w : Fin t → Fin n, f (List.ofFn w)

@[simp] theorem mean_zero (f : List (Fin n) → ℝ) : mean 0 f = f [] := by
  simp [mean]

theorem mean_succ (t : ℕ) (f : List (Fin n) → ℝ) :
    mean (t+1) f = (n:ℝ)⁻¹ * ∑ i : Fin n, mean t (fun w => f (i::w)) := by
  unfold mean
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=t) (fun _ => Fin n))
    (fun w => f (List.ofFn w)), Fintype.sum_prod_type, ← mul_sum, ← mul_assoc, ← pow_succ']
  simp [Fin.consEquiv, List.ofFn_cons]

theorem mean_const (hn : 0 < n) (t : ℕ) (a : ℝ) :
    mean t (fun _ : List (Fin n) => a) = a := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp [mean, Fintype.card_fun, ← mul_assoc, ← mul_pow, hn']

theorem mean_add (t : ℕ) (f g : List (Fin n) → ℝ) :
    mean t (fun w => f w + g w) = mean t f + mean t g := by
  rw [mean, mean, mean, sum_add_distrib, mul_add]

theorem mean_smul (t : ℕ) (a : ℝ) (f : List (Fin n) → ℝ) :
    mean t (fun w => a * f w) = a * mean t f := by
  rw [mean, mean, ← mul_sum, mul_left_comm]

theorem mean_mono (t : ℕ) {f g : List (Fin n) → ℝ}
    (h : ∀ w : List (Fin n), w.length = t → f w ≤ g w) :
    mean t f ≤ mean t g := by
  unfold mean
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => h _ (List.length_ofFn)) (by positivity)

theorem mean_nonneg (t : ℕ) {f : List (Fin n) → ℝ} (h : ∀ w, 0 ≤ f w) :
    0 ≤ mean t f :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => h _)

theorem sum_hit (S : Finset (Fin n)) (x y : ℝ) :
    (∑ i : Fin n, if i ∈ S then x else y) = S.card * x + ((n:ℝ)-S.card) * y := by
  have h : S.card ≤ n := by simpa using card_le_univ S
  rw [sum_ite, show univ.filter (fun i => i ∈ S) = S by ext; simp,
    show univ.filter (fun i => i ∉ S) = Sᶜ by ext; simp]
  simp [card_compl, Nat.cast_sub h]

end

def occupancy {n : ℕ} (i : Fin n) (w : List (Fin n)) : ℕ := w.count i

noncomputable section
variable {n : ℕ}

def mass (i : Fin n) (t k : ℕ) : ℝ :=
  mean t (fun w => if occupancy i w = k then 1 else 0)

private theorem occ (i j : Fin n) (w : List (Fin n)) :
    occupancy i (j::w) = if j ∈ ({i} : Finset _) then occupancy i w + 1 else occupancy i w := by
  by_cases e : j = i <;> simp [occupancy, List.count_cons, e]

theorem expected_occupancy (i : Fin n) (t : ℕ) :
    mean t (fun w => (occupancy i w : ℝ)) = t / (n:ℝ) := by
  have hn := i.pos
  induction t with
  | zero => simp [occupancy]
  | succ t ih =>
    rw [mean_succ]
    have h (j : Fin n) :
        mean t (fun w => (occupancy i (j::w) : ℝ)) =
        if j ∈ ({i} : Finset _) then (t:ℝ)/n+1 else (t:ℝ)/n := by
      by_cases hj : j ∈ ({i} : Finset _)
      · simp only [occ, if_pos hj, Nat.cast_add, Nat.cast_one, mean_add, ih, mean_const hn]
      · simp only [occ, if_neg hj, ih]
    simp_rw [h]
    rw [sum_hit, card_singleton]
    push_cast
    field_simp
    ring

private theorem mass_zero (i : Fin n) (t : ℕ) :
    mass i (t+1) 0 = (1-1/(n:ℝ)) * mass i t 0 := by
  rw [mass, mean_succ]
  have h (j : Fin n) : mean t (fun w => if occupancy i (j::w) = 0 then 1 else 0) =
      if j ∈ ({i} : Finset _) then 0 else mass i t 0 := by
    by_cases hj : j ∈ ({i} : Finset _)
    · simp [occ, hj, mean_const i.pos]
    · simp only [occ, if_neg hj, mass]
  simp_rw [h]
  rw [sum_hit, card_singleton]
  push_cast
  have hn := i.pos
  field_simp

private theorem mass_succ (i : Fin n) (t k : ℕ) :
    mass i (t+1) (k+1) = (1/(n:ℝ)) * mass i t k + (1-1/(n:ℝ)) * mass i t (k+1) := by
  rw [mass, mean_succ]
  have h (j : Fin n) : mean t (fun w => if occupancy i (j::w) = k+1 then 1 else 0) =
      if j ∈ ({i} : Finset _) then mass i t k else mass i t (k+1) := by
    by_cases hj : j ∈ ({i} : Finset _) <;> simp only [occ, hj, ↓reduceIte, Nat.add_right_cancel_iff, mass]
  simp_rw [h]
  rw [sum_hit, card_singleton]
  push_cast
  have hn := i.pos
  field_simp

/-- The probability of exactly k balls in bin i after t tosses. -/
theorem binomial (i : Fin n) (t k : ℕ) :
    mass i t k = t.choose k * (1/(n:ℝ))^k * (1-1/(n:ℝ))^(t-k) := by
  induction t generalizing k with
  | zero => cases k <;> simp [mass, occupancy]
  | succ t ih =>
    cases k with
    | zero => rw [mass_zero, ih]; simp [pow_succ']
    | succ k =>
      rw [mass_succ, ih, ih, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
      by_cases h : k < t
      · rw [show t-k = (t-(k+1))+1 by omega, pow_succ (1-1/(n:ℝ))]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : t < k+1)]
        push_cast
        ring

def H (b : ℕ) : ℝ := ∑ j ∈ range b, ((j:ℝ)+1)⁻¹

@[simp] theorem H_zero : H 0 = 0 := by simp [H]
theorem H_succ (b : ℕ) : H (b+1) = H b + ((b:ℝ)+1)⁻¹ := sum_range_succ _ _

theorem H_nonneg (b : ℕ) : 0 ≤ H b :=
  sum_nonneg fun _ _ => by positivity

/-- The additive error in the logarithmic approximation is between 0 and 1. -/
theorem H_bounds (b : ℕ) : Real.log ((b:ℝ)+1) ≤ H b ∧ H b ≤ 1 + Real.log b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [H_succ, Nat.cast_succ]
    constructor
    · have h := Real.log_le_sub_one_of_pos
        (by positivity : 0 < ((b:ℝ)+1+1) / (b+1))
      rw [Real.log_div (by positivity) (by positivity),
        add_div, div_self (by positivity : (b:ℝ)+1 ≠ 0), one_div] at h
      linarith [ih.1]
    · by_cases hb : b = 0
      · simp [hb]
      have h := Real.log_le_sub_one_of_pos
        (by positivity : 0 < (b:ℝ) / (b+1))
      rw [Real.log_div (by positivity) (by positivity),
        show (b:ℝ)/(b+1) = 1 - ((b:ℝ)+1)⁻¹ by field_simp] at h
      linarith [ih.2]
end
end CLRS.Prob.Bins
