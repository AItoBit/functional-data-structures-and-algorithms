import Linear.Bucket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp

/-! # Uniform bucket labels and occupancy

A tape of length t ranges over all n^t words with equal weights. This
finite model uses only bucket labels, which are sufficient to compute the
quadratic occupancy budget. -/

open Finset Filter Topology
namespace CLRS.Linear.Bucket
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

theorem occupancy_square (i : Fin n) (t : ℕ) :
    mean t (fun w => (occupancy i w : ℝ)^2) =
      (t:ℝ)/n + (t:ℝ)*((t:ℝ)-1)/(n:ℝ)^2 := by
  have hn := i.pos
  have hn' : (n:ℝ) ≠ 0 := by positivity
  induction t with
  | zero => simp [occupancy]
  | succ t ih =>
    rw [mean_succ]
    let s := (t:ℝ)/n + (t:ℝ)*((t:ℝ)-1)/(n:ℝ)^2
    have h (j : Fin n) :
        mean t (fun w => (occupancy i (j::w) : ℝ)^2) =
          if j ∈ ({i}:Finset _) then s + 2*((t:ℝ)/n)+1 else s := by
      by_cases hj : j ∈ ({i}:Finset _)
      · simp only [occ,if_pos hj,Nat.cast_add,Nat.cast_one]
        simp_rw [show ∀ x : ℝ, (x+1)^2 = x^2 + 2*x + 1 by intro x; ring]
        rw [mean_add,mean_add,mean_smul,expected_occupancy,mean_const hn,ih]
      · simp only [occ,if_neg hj,ih,s]
    simp_rw [h]
    rw [sum_hit,card_singleton,Nat.cast_one]
    push_cast
    dsimp [s]
    field_simp
    ring

theorem equation82 (i : Fin n) :
    mean n (fun w => (occupancy i w : ℝ)^2) = 2-1/(n:ℝ) := by
  rw [occupancy_square]
  have hn := i.pos
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem mean_sum {ι : Type*} [Fintype ι] (t : ℕ) (g : ι → List (Fin n) → ℝ) :
    mean t (fun w => ∑ i, g i w) = ∑ i, mean t (g i) := by
  simp only [mean, ← mul_sum]
  rw [sum_comm]

/-- Linear setup plus the quadratic per-bucket budget. -/
def budget (w : List (Fin n)) : ℝ := (w.length : ℝ) + ∑ i, (occupancy i w : ℝ)^2

theorem expected_budget (hn : 0 < n) :
    mean n (@budget n) = 3*n-1 := by
  unfold budget
  rw [mean_add,mean_sum]
  simp_rw [equation82]
  have he : mean n (fun w : List (Fin n) => (w.length:ℝ)) = n := by
    unfold mean
    simp [Fintype.card_fun,← mul_assoc,← mul_pow,show (n:ℝ) ≠ 0 by positivity]
  rw [he]
  simp
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end
end CLRS.Linear.Bucket
