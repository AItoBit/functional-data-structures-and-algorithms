import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Median of three distinct ranks

A sample is an unordered triple, represented in increasing rank order.
Each unordered sample receives the same mass.
-/
namespace CLRS.Quick.Median

abbrev Triple (n : ℕ) := Σ j : Fin n, Fin j.val × Fin (n-1-j.val)

instance (n : ℕ) : Fintype (Triple n) := by
  unfold Triple
  infer_instance

def median {n : ℕ} (a : Triple n) := a.1
def lower {n : ℕ} (a : Triple n) : Fin n := ⟨a.2.1, by have := a.2.1.isLt; have := a.1.isLt; omega⟩
def upper {n : ℕ} (a : Triple n) : Fin n :=
  ⟨a.1.val + 1 + a.2.2.val, by have := a.2.2.isLt; omega⟩

theorem ordered {n : ℕ} (a : Triple n) : lower a < median a ∧ median a < upper a := by
  have h := a.2.1.isLt
  change a.2.1.val < a.1.val ∧ a.1.val < a.1.val + 1 + a.2.2.val
  omega

def rankTriple {n : ℕ} (a b c : Fin n) (ab : a < b) (bc : b < c) : Triple n :=
  ⟨b, ⟨a,ab⟩, ⟨c.val-b.val-1,by
    have hc := c.isLt
    change b.val < c.val at bc
    omega⟩⟩

theorem rankTriple_spec {n : ℕ} (a b c : Fin n) (ab : a < b) (bc : b < c) :
    lower (rankTriple a b c ab bc) = a ∧ median (rankTriple a b c ab bc) = b ∧
      upper (rankTriple a b c ab bc) = c := by
  refine ⟨rfl,rfl,Fin.ext ?_⟩
  change b.val+1+(c.val-b.val-1) = c.val
  change b.val < c.val at bc
  omega

def fiber {n : ℕ} (j : Fin n) : {t : Triple n // median t = j} ≃ Fin j.val × Fin (n-1-j.val) where
  toFun t := t.2 ▸ t.1.2
  invFun v := ⟨⟨j,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨i,v⟩,h⟩
    change i = j at h
    subst i
    rfl
  right_inv := by intro w; rfl

theorem samples {n : ℕ} (j : Fin n) :
    Fintype.card {t : Triple n // median t = j} = j.val*(n-1-j.val) := by
  rw [Fintype.card_congr (fiber j), Fintype.card_prod]
  simp


open Finset
noncomputable section

def weight (n j : ℕ) : ℝ := (j:ℝ) * (n-1-j)
def total (n : ℕ) : ℝ := (n:ℝ)*(n-1)*(n-2)/6

theorem sum_rank (n : ℕ) : (∑ j ∈ range n, (j:ℝ)) = n*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem weight_sum {n m : ℕ} (hm : m ≤ n) :
    (∑ j ∈ range m, weight n j) = (m:ℝ)*(m-1)*(3*n-2*m-2)/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih (by omega),Nat.cast_succ,weight]
    ring

theorem total_mass (n : ℕ) : (Fintype.card (Triple n) : ℝ) = total n := by
  classical
  have E : Fintype.card (Triple n) = ∑ j : Fin n, j.val*(n-1-j.val) := by
    unfold Triple
    rw [Fintype.card_sigma]
    simp
  rw [E, Nat.cast_sum]
  have h (j : Fin n) : (↑(j.val * (n-1-j.val)) : ℝ) = weight n j.val := by
    have := j.isLt
    rw [Nat.cast_mul, Nat.cast_sub (by omega : j.val ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n)]
    simp [weight]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range,weight_sum le_rfl]
  unfold total
  ring

def prob {n : ℕ} (j : Fin n) : ℝ :=
  (Fintype.card {t : Triple n // median t = j}:ℝ) / Fintype.card (Triple n)

theorem exact_prob {n : ℕ} (j : Fin n) :
    prob j = weight n j.val / total n := by
  rw [prob,samples,total_mass]
  have := j.isLt
  rw [Nat.cast_mul,Nat.cast_sub (by omega : j.val ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n)]
  simp [weight]

end
end CLRS.Quick.Median
