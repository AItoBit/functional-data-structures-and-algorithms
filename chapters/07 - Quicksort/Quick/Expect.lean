import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Comparisons under a uniform permutation of pivot priorities

A pivot priority is a rank in an independent random permutation. Each active
rank interval takes its least-priority element first. Thus a pair is tested
exactly when one of its endpoints is the least-priority member of its interval.
-/
namespace CLRS.Quick.Expect
open Finset Filter Real Asymptotics Equiv
noncomputable section

abbrev Order (n : ℕ) := Perm (Fin n)
def mean {n : ℕ} (X : Order n → ℝ) : ℝ := (∑ p, X p) / (n.factorial:ℝ)

theorem mean_const (n : ℕ) (r : ℝ) : mean (fun _ : Order n => r) = r := by
  simp [mean,Order,Fintype.card_perm, nsmul_eq_mul, mul_div_cancel_left₀, Nat.factorial_ne_zero]

theorem mean_sum {n : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Order n → ℝ) :
    mean (fun p => ∑ i ∈ s, X i p) = ∑ i ∈ s, mean (X i) := by
  unfold mean
  rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]

def first {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (p : Order n) : ℝ :=
  if ∀ j ∈ S, p i ≤ p j then 1 else 0

theorem first_sum {n : ℕ} (S : Finset (Fin n)) (hne : S.Nonempty) (p : Order n) :
    ∑ i ∈ S, first S i p = 1 := by
  obtain ⟨i,hi,hm⟩ := S.exists_min_image p hne
  rw [sum_eq_single i]
  · exact if_pos hm
  · intro j hj hji
    have e : ¬ ∀ k ∈ S, p j ≤ p k := fun h =>
      hji (p.injective ((h i hi).antisymm (hm j hj)))
    exact if_neg e
  · exact fun h => (h hi).elim

theorem first_same {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) : mean (first S i) = mean (first S j) := by
  have inv (k : Fin n) : swap i j k ∈ S ↔ k ∈ S := by
    by_cases h : k = i
    · subst k; simp [hi,hj]
    by_cases h' : k = j
    · subst k; simp [hi,hj]
    rw [swap_apply_of_ne_of_ne h h']
  have same (p : Order n) :
      first S i p = first S j ((Equiv.mulRight (swap i j)) p) := by
    unfold first
    congr 1
    apply propext
    change (∀ k ∈ S, p i ≤ p k) ↔ (∀ k ∈ S, p (swap i j j) ≤ p (swap i j k))
    rw [swap_apply_right]
    constructor
    · intro h k hk
      exact h (swap i j k) ((inv k).mpr hk)
    · intro h k hk
      simpa using h (swap i j k) ((inv k).mpr hk)
  unfold mean
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight (swap i j)) _ _ same

theorem first_probability {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    mean (first S i) = 1 / S.card := by
  have h : (∑ j ∈ S, mean (first S j)) = 1 := by
    rw [← mean_sum]
    simp_rw [first_sum S ⟨i,hi⟩, mean_const]
  rw [sum_congr rfl (fun j hj => first_same hj hi),sum_const,nsmul_eq_mul] at h
  exact (eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne')).mpr (by linarith)

def comparison {n : ℕ} (i j : Fin n) (p : Order n) : ℝ :=
  if i < j then first (Icc i j) i p + first (Icc i j) j p else 0

theorem comparison_indicator {n : ℕ} {i j : Fin n} (h : i < j) (p : Order n) :
    comparison i j p =
      if (∀ k ∈ Icc i j, p i ≤ p k) ∨ (∀ k ∈ Icc i j, p j ≤ p k) then 1 else 0 := by
  rw [comparison,if_pos h]
  have hi : i ∈ Icc i j := mem_Icc.mpr ⟨le_rfl,h.le⟩
  have hj : j ∈ Icc i j := mem_Icc.mpr ⟨h.le,le_rfl⟩
  unfold first
  by_cases a : ∀ k ∈ Icc i j, p i ≤ p k
  · have b : ¬ ∀ k ∈ Icc i j, p j ≤ p k := fun b =>
      h.ne (p.injective ((a j hj).antisymm (b i hi)))
    rw [if_pos a,if_neg b,if_pos (Or.inl a),add_zero]
  · by_cases b : ∀ k ∈ Icc i j, p j ≤ p k
    · rw [if_neg a,if_pos b,if_pos (Or.inr b),zero_add]
    · rw [if_neg a,if_neg b,if_neg (not_or.mpr ⟨a,b⟩),zero_add]

theorem mean_comparison {n : ℕ} (i j : Fin n) (h : i < j) :
    mean (comparison i j) = 2 / ((j.val-i.val+1 : ℕ):ℝ) := by
  have a := first_probability (mem_Icc.mpr ⟨le_rfl,h.le⟩ : i ∈ Icc i j)
  have b := first_probability (mem_Icc.mpr ⟨h.le,le_rfl⟩ : j ∈ Icc i j)
  have c : (Icc i j).card = j.val-i.val+1 := by
    rw [Fin.card_Icc]
    omega
  unfold mean at *
  simp_rw [comparison,if_pos h, sum_add_distrib, add_div, a,b,c]
  ring

def comparisons {n : ℕ} (p : Order n) : ℝ := ∑ i, ∑ j, comparison i j p

theorem mean_comparisons (n : ℕ) :
    mean (comparisons (n:=n)) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then 2 / ((j.val-i.val+1 : ℕ):ℝ) else 0 := by
  unfold comparisons
  simp_rw [mean_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i < j
  · exact (if_pos h).symm ▸ mean_comparison i j h
  · simp [comparison,h,mean]

end
end CLRS.Quick.Expect
