import Heap.Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace CLRS.Heap.Geometry
open Finset

/-- Descendants at distance h in the infinite binary tree fill this interval. -/
def Layer (i h j : ℕ) := 2^h * i ≤ j ∧ j < 2^h * (i+1)

theorem layer_zero (i j : ℕ) : Layer i 0 j ↔ i = j := by
  simp only [Layer, Nat.pow_zero, Nat.one_mul]; omega

theorem layer_step (i h j : ℕ) :
    Layer i (h+1) j ↔ Layer i h (parent j) := by
  unfold Layer parent
  rw [show (2:ℕ)^(h+1) = 2^h * 2 from rfl, Nat.mul_right_comm, Nat.mul_right_comm (2^h) 2 (i+1)]
  omega

theorem layer_ancestor {i h j : ℕ} (hi : 1 ≤ i) (hj : Layer i h j) :
    Descends i j := by
  induction h generalizing j with
  | zero =>
    have e := (layer_zero i j).mp hj
    subst j
    exact .root
  | succ h ih =>
    have h2 : 2 ≤ j := by
      have hh := hj.1
      have hp := Nat.two_pow_pos h
      rw [show (2:ℕ)^(h+1) = 2^h * 2 from rfl, Nat.mul_right_comm] at hh
      have hmul := Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_right (2^h) hi)
      omega
    exact .step h2 (ih ((layer_step _ _ _).mp hj))

theorem has_level {i : ℕ} (n h : ℕ) :
    (∃ j ≤ n, Layer i h j) ↔ i ≤ n / 2^h := by
  have hp := Nat.two_pow_pos h
  constructor
  · rintro ⟨j,hj,h⟩
    exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h.1.trans hj)
  · intro he
    have hh := (Nat.le_div_iff_mul_le hp).mp he
    refine ⟨2^h*i, by simpa [Nat.mul_comm] using hh,le_rfl,?_⟩
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp

/-- The subtree height is the greatest distance attained by a descendant. -/
theorem subtree_height {n i h : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    Nat.log 2 (n/i) = h ↔ i ≤ n/2^h ∧ n/2^(h+1) < i := by
  have hn : n/i ≠ 0 := (Nat.div_pos hin hi).ne'
  rw [Nat.log_eq_iff (Or.inr ⟨by decide,hn⟩)]
  constructor
  · intro ⟨a,b⟩
    exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hi).mp a),
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hi).mp b)⟩
  · intro ⟨a,b⟩
    exact ⟨(Nat.le_div_iff_mul_le hi).mpr (by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp a),
      (Nat.div_lt_iff_lt_mul hi).mpr (by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp b)⟩

end CLRS.Heap.Geometry

namespace CLRS.Heap.Geometry
open Finset

theorem height_count (n h : ℕ) :
    ((range n).filter (fun i => Nat.log 2 (n/(i+1)) = h)).card ≤
      (n + 2^(h+1) - 1) / 2^(h+1) := by
  let d := 2^h
  have hd : 0 < d := Nat.two_pow_pos h
  have he : 2^(h+1) = 2*d := by
    change 2^h*2 = 2*d
    omega
  let s := (range n).filter (fun i => Nat.log 2 (n/(i+1)) = h)
  let t := range ((n + 2*d - 1)/(2*d))
  change s.card ≤ _
  rw [he]
  rw [← Finset.card_range ((n + 2*d - 1)/(2*d))]
  apply Finset.card_le_card_of_injOn (fun i => i - n/(2*d)) ?_ ?_
  · intro i hi
    have hh := Finset.mem_filter.mp hi
    have h := (subtree_height (by omega : 0 < i+1)
      (by have := Finset.mem_range.mp hh.1; omega)).mp hh.2
    rw [he] at h
    change i+1 ≤ n/d ∧ n/(2*d) < i+1 at h
    have hlo := Nat.div_mul_le_self (n + 2*d - 1) (2*d)
    have hmid : n/d ≤ (n + 2*d - 1)/(2*d) + n/(2*d) := by
      have hq : n/d = n/(2*d) * 2 + (n/d)%2 := by
        have h₁ := Nat.mod_add_div (n/d) 2
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 2] at h₁
        omega
      have hm := Nat.mod_lt n (show 0 < 2*d by omega)
      have hr := Nat.mod_add_div n (2*d)
      have hfloor := Nat.div_mul_le_self n (2*d)
      have hc : n/(2*d) ≤ (n + 2*d - 1)/(2*d) := Nat.div_le_div_right (by omega)
      by_cases hh : n/d % 2 = 0
      · omega
      · have ho : n/(2*d)*2+1 ≤ n/d := by omega
        have h₁ := (Nat.le_div_iff_mul_le hd).mp ho
        have h₂ : (n/(2*d)+1)*(2*d) ≤ n+2*d-1 := by
          rw [Nat.add_mul]
          rw [Nat.add_mul, Nat.mul_assoc] at h₁
          omega
        have h₃ := (Nat.le_div_iff_mul_le (show 0 < 2*d by omega)).mpr h₂
        omega
    change i - n/(2*d) ∈ range ((n+2*d-1)/(2*d)) 
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj e
    have aux (k : ℕ) (hk : k ∈ s) : n/(2*d) ≤ k := by
      have h := Finset.mem_filter.mp hk
      have h' := (subtree_height (by omega : 0 < k+1)
        (by have := Finset.mem_range.mp h.1; omega)).mp h.2
      rw [he] at h'
      omega
    have := aux i hi
    have := aux j hj
    change i - n/(2*d) = j - n/(2*d) at e
    omega

end CLRS.Heap.Geometry

namespace CLRS.Heap.Geometry
open Finset

/-- Summing the number of nodes with height at least one, at least two,
and so on gives the total height budget used by bottom-up construction. -/
theorem geometric_budget (n k : ℕ) :
    (∑ j ∈ range k, n / 2^(j+1)) ≤ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    have e (j : ℕ) : n / 2^(j+1+1) = (n/2) / 2^(j+1) := by
      rw [Nat.div_div_eq_div_mul]
      congr 1
      exact Nat.mul_comm _ _
    simp_rw [e]
    have h := ih (n/2)
    change (∑ j ∈ range k, n / 2 / 2^(j+1)) + n/2 ≤ n
    omega

end CLRS.Heap.Geometry
