import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite probability of a balanced split -/
namespace CLRS.Quick.Rates
open Finset
noncomputable section

/-- Require both child sizes to exceed alpha times their combined size.
There are n equally likely pivot ranks, and exactly n-1 nonpivot keys. -/
def goodRanks (n : ℕ) (α : ℝ) :=
  (range n).filter fun (q : ℕ) =>
    α*(n-1:ℝ) < (q:ℝ) ∧ α*(n-1:ℝ) < ((n:ℝ)-1-(q:ℝ))

def goodProbability (n : ℕ) (α : ℝ) : ℝ := (goodRanks n α).card / (n:ℝ)

/-- The integer endpoints use strict inequalities, including when alpha
times n−1 is an integer. -/
theorem good_ranks_interval {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (ha : 0 < α) :
    let k := ⌊α*(n-1:ℝ)⌋₊+1
    goodRanks n α = Icc k (n-1-k) := by
  let k := ⌊α*(n-1:ℝ)⌋₊+1
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 ≤ α*(n-1:ℝ) := mul_nonneg ha.le (sub_nonneg.mpr hn')
  have hf (q : ℕ) : α*(n-1:ℝ) < (q:ℝ) ↔ k ≤ q := by
    exact (Nat.floor_lt hp).symm
  ext q
  simp only [goodRanks,mem_filter,mem_range,mem_Icc]
  constructor
  · intro ⟨hl,lo,hi⟩
    have e : ((n:ℝ)-1-(q:ℝ)) = ((n-1-q:ℕ):ℝ) := by
      push_cast [Nat.cast_sub (show q ≤ n-1 by omega),Nat.cast_sub (show 1≤n by omega)]
      rfl
    rw [e] at hi
    have a := (hf q).mp lo
    have b := (hf (n-1-q)).mp hi
    exact ⟨a,by omega⟩
  · intro ⟨lo,hi⟩
    have h : q < n := by omega
    have e : ((n:ℝ)-1-(q:ℝ)) = ((n-1-q:ℕ):ℝ) := by
      push_cast [Nat.cast_sub (show q ≤ n-1 by omega),Nat.cast_sub (show 1≤n by omega)]
      rfl
    exact ⟨h,(hf q).mpr lo, e ▸ (hf (n-1-q)).mpr (by omega)⟩

theorem good_ranks_count {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (ha : 0 < α) :
    (goodRanks n α).card = n - 2*(⌊α*(n-1:ℝ)⌋₊+1) := by
  rw [good_ranks_interval hn ha,Nat.card_Icc]
  omega

/-- Exercise 7.2-6 with an explicit finite-size error. -/
theorem good_probability_error {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (ha : 0 < α) (ha' : α ≤ 1/2) :
    |goodProbability n α - (1-2*α)| ≤ 2/(n:ℝ) := by
  let k := ⌊α*(n-1:ℝ)⌋₊+1
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have nn : (0:ℝ) < n := by linarith
  have hp : 0 ≤ α*(n-1:ℝ) := mul_nonneg ha.le (by linarith)
  have hk : α*(n-1:ℝ) < (k:ℝ) ∧ (k:ℝ) ≤ α*(n-1:ℝ)+1 := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨Nat.lt_floor_add_one _,add_le_add_right (Nat.floor_le hp) _⟩
  rw [goodProbability, good_ranks_count hn ha]
  change |((n-2*k:ℕ):ℝ)/(n:ℝ) - (1-2*α)| ≤ 2/(n:ℝ)
  rw [abs_le]
  by_cases h : 2*k ≤ n
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · have h₁ : (n:ℝ)*(1-2*α)-2 ≤ n-2*k := by nlinarith only [hk.2,ha.le]
      have h₂ := (le_div_iff₀ nn).mpr (show (1-2*α-2/(n:ℝ))*n ≤ n-2*k by
        rw [sub_mul, div_mul_cancel₀ _ nn.ne']; linarith)
      linarith
    · have h₁ : (n:ℝ)-2*k ≤ (1-2*α)*(n:ℝ)+2 := by nlinarith only [hk.1,ha']
      have h₂ := (div_le_iff₀ nn).mpr (show (n:ℝ)-2*k ≤ (1-2*α+2/(n:ℝ))*n by
        rw [add_mul,div_mul_cancel₀ _ nn.ne']; exact h₁)
      linarith
  · have hh : (n:ℝ) ≤ 2*k := by exact_mod_cast Nat.le_of_lt (not_le.mp h)
    have h₁ : (1-2*α)*(n:ℝ) ≤ 2 := by nlinarith only [hk.2,hh,ha.le]
    have h₂ := (le_div_iff₀ nn).mpr h₁
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt (not_le.mp h)),Nat.cast_zero,zero_div,zero_sub]
    constructor
    · linarith
    · have : 0 ≤ 2 / (n:ℝ) := by positivity
      linarith

end
end CLRS.Quick.Rates
