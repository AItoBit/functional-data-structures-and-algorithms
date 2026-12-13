import Linear.BucketWork

/-! # Exact bucket examples and worst-case input -/
namespace CLRS.Linear.Bucket
open Finset
noncomputable section

/-- Distinct decreasing keys all in the first bucket. -/
def worstKeys (n : ℕ) : List ℝ := List.ofFn (fun j : Fin n => (n-j.val:ℝ)/((n:ℝ)^2+1))

theorem worst_keys_range {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ worstKeys n, 0 ≤ x ∧ x < 1 / (n:ℝ) := by
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  have p : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast j.isLt.le)) (by positivity),?_⟩
  rw [div_lt_div_iff₀ (by positivity) p]
  nlinarith [mul_nonneg p.le (show (0:ℝ) ≤ j.val by positivity)]

theorem worst_keys_descending (n : ℕ) :
    (worstKeys n).Pairwise (fun a b => b < a) := by
  rw [worstKeys,List.pairwise_ofFn]
  intro i j h
  have g : (i.val:ℝ) < j.val := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem worst_bucket {n : ℕ} (hn : 0 < n) :
    2 * insWork id (index hn) (worstKeys n) = 2*n + n*(n-1) := by
  let z : Fin n := ⟨0,hn⟩
  have first : ∀ a ∈ worstKeys n, index hn a = z := by
    intro a ha
    have H := worst_keys_range hn a ha
    apply Fin.ext
    change (index hn a).val = 0
    by_cases h : 1 < n
    · have R := (index_lt (by decide : 0 < 1) h a).mpr
        (by simpa only [Nat.cast_one] using H.2)
      omega
    · have HN := (index hn a).isLt; omega
  have hi : distribute (index hn) (worstKeys n) z = worstKeys n := by
    rw [distribute_eq,List.filter_eq_self]
    intro a ha
    simp [first a ha]
  have hother (i : Fin n) (h : i ≠ z) :
      distribute (index hn) (worstKeys n) i = [] := by
    rw [distribute_eq,List.filter_eq_nil_iff]
    intro a ha
    simp [first a ha,Ne.symm h]
  have H := insCost_rev id (worstKeys n) (worst_keys_descending n)
  unfold insWork
  rw [sum_eq_single z (fun i _ h => by rw [hother i h]; rfl) (by simp),hi]
  rw [Nat.mul_add,H]
  simp [worstKeys]

end
end CLRS.Linear.Bucket

namespace CLRS.Linear.Bucket

def tenth (x : Fin 100) : Fin 10 := ⟨x.val/10,by have := x.isLt; omega⟩
def exerciseInput : List (Fin 100) := [79,13,16,64,39,20,89,53,71,42]

/-- Exercise 8.4-1. Hundredths give an exact executable representation. -/
theorem exercise841 :
    (List.ofFn (sortedBuckets id tenth exerciseInput)).map (fun xs => xs.map Fin.val) =
      [[],[13,16],[20],[39],[42],[53],[64],[71,79],[89],[]] ∧
    (sort id tenth exerciseInput).map Fin.val = [13,16,20,39,42,53,64,71,79,89] := by
  decide +kernel

open Finset
noncomputable section

def heads (p : Bool × Bool) : ℝ := (if p.1 then 1 else 0) + (if p.2 then 1 else 0)
def twoFlipMean (f : Bool × Bool → ℝ) : ℝ := (∑ p,f p)/4

/-- The expected square and the square of the mean differ by 1/2. -/
theorem exercise843 :
    twoFlipMean (fun p => heads p ^ 2) = 3/2 ∧ twoFlipMean heads ^ 2 = 1 := by
  norm_num [twoFlipMean,heads,Fintype.sum_prod_type,Fintype.sum_bool]

end
end CLRS.Linear.Bucket
