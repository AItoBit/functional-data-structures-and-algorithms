import Heap.BuildExamples
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Child subtree sizes in an array heap -/
namespace CLRS.Heap.Build
open Finset Geometry

theorem finite_sorted_min_heap {α : Type*} [Preorder α] {A : ℕ → α} {n : ℕ}
    (h : MonotoneOn A (Set.Icc 1 n)) : MinHeap A n := by
  intro i hi hn
  exact h ⟨by unfold parent; omega, by unfold parent; omega⟩ ⟨by omega,hn⟩ (by unfold parent; omega)

/-- Count active nodes in one layer of a subtree. -/
def layerWidth (n i d : ℕ) := min (2^d) (n+1-2^d*i)

instance layerDecidable (i d j : ℕ) : Decidable (Layer i d j) := by
  unfold Layer
  infer_instance

theorem layerWidth_card (n i d : ℕ) :
    ((range (n+1)).filter (Layer i d)).card = layerWidth n i d := by
  let a := 2^d*i
  let b := 2^d*(i+1)
  have e : (range (n+1)).filter (Layer i d) = Ico a (min (n+1) b) := by
    ext j
    simp [Layer,a,b,and_assoc,and_left_comm]
  rw [e,Nat.card_Ico]
  unfold layerWidth
  have hb : b = a + 2^d := by simp [a,b,Nat.mul_add]
  change min (n+1) b - a = min (2^d) (n+1-a)
  rw [hb]
  generalize 2^d = w at *
  clear_value a
  omega

def subtreeThrough (n i depth : ℕ) := ∑ d ∈ range depth, layerWidth n i d

def subtreeSize (n i : ℕ) := subtreeThrough n i (Nat.log 2 (n/i)+1)

theorem width_zero {n i d : ℕ} (hi : 0 < i) (hd : Nat.log 2 (n/i) < d) :
    layerWidth n i d = 0 := by
  have h : n < 2^d*i := (Nat.div_lt_iff_lt_mul hi).mp
    (Nat.lt_pow_of_log_lt (by decide : 1 < 2) hd)
  rw [layerWidth, Nat.sub_eq_zero_of_le (by omega), min_zero]

theorem subtreeThrough_eq {n i d : ℕ} (hi : 0 < i) (hd : Nat.log 2 (n/i)+1 ≤ d) :
    subtreeThrough n i d = subtreeSize n i := by
  symm
  apply sum_subset (range_mono hd)
  intro k hk hk'
  simp only [mem_range] at hk hk'
  exact width_zero hi (by omega)

theorem width_step (n i d : ℕ) :
    layerWidth n i (d+1) = layerWidth n (2*i) d + layerWidth n (2*i+1) d := by
  unfold layerWidth
  rw [pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  let a := 2^d * (2*i)
  change min (2^d*2) (n+1-a) = min (2^d) (n+1-a) + min (2^d) (n+1-(a+2^d))
  omega

theorem subtreeThrough_step {n i : ℕ} (hi : i ≤ n) (d : ℕ) :
    subtreeThrough n i (d+1) = 1 + subtreeThrough n (2*i) d + subtreeThrough n (2*i+1) d := by
  unfold subtreeThrough
  rw [sum_range_succ',show layerWidth n i 0 = 1 by simp only [layerWidth,pow_zero,one_mul]; omega]
  simp_rw [width_step]
  rw [sum_add_distrib]
  omega

private theorem powers (h : ℕ) : (∑ j ∈ range h, (2:ℕ)^j) = 2^h-1 := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [sum_range_succ,ih,pow_succ]
      have := Nat.two_pow_pos h
      omega

theorem child_widths {n i h : ℕ} (hi : 1 ≤ i) (hh : 2^(h+1)*i ≤ n) :
    ∀ d < h, layerWidth n (2*i) d = 2^d ∧ layerWidth n (2*i+1) d = 2^d := by
  intro d hd
  have w : 2^d * (2*i+2) ≤ 2^(h+1)*i := calc
    _ ≤ 2^d * (4*i) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^(d+2)*i := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold layerWidth
  have r : 2^d*(2*i+1)+2^d ≤ n := by
    calc
      _ = 2^d*(2*i+2) := by simp only [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ n := w.trans hh
  have l : 2^d*(2*i)+2^d ≤ n := (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _).trans r
  omega

/-- Both child subtrees have at least the full levels and at most one
additional level of that width. The children together exclude the root. -/
theorem child_sizes_aux {n i h : ℕ} (hi : 1 ≤ i) (hh : Nat.log 2 (n/i) = h+1) :
    let l := subtreeSize n (2*i)
    let r := subtreeSize n (2*i+1)
    subtreeSize n i = 1+l+r ∧
      2^h-1 ≤ l ∧ 2^h-1 ≤ r ∧ l ≤ 2^(h+1)-1 ∧ r ≤ 2^(h+1)-1 := by
  have a : 2^(h+1) ≤ n/i := Nat.pow_le_of_le_log (by intro e; simp [e] at hh) (by omega)
  have b : n/i < 2^(h+2) := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by omega)
  have w := (Nat.le_div_iff_mul_le hi).mp a
  have u := (Nat.div_lt_iff_lt_mul hi).mp b
  have hin : i ≤ n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans w
  have c (j : ℕ) (hj : 2*i ≤ j) :
      Nat.log 2 (n/j)+1 ≤ h+1 := by
    have e : n/j < 2^(h+1) := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (u.trans_le (by rw [pow_succ, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hj))
    by_cases hz : n/j = 0
    · simp [hz]
    · have lt := Nat.log_lt_of_lt_pow hz e
      omega
  have el := subtreeThrough_eq (i := 2*i) (n := n) (d := h+1) (by omega) (c _ (by omega))
  have er := subtreeThrough_eq (i := 2*i+1) (n := n) (d := h+1) (by omega) (c _ (by omega))
  have low := child_widths hi w
  have bounds (j : ℕ) (hj : ∀ d < h, layerWidth n j d = 2^d) :
      2^h-1 ≤ subtreeThrough n j (h+1) ∧ subtreeThrough n j (h+1) ≤ 2^(h+1)-1 := by
    have e : subtreeThrough n j h = 2^h-1 := by
      unfold subtreeThrough
      rw [← powers h]
      exact sum_congr rfl fun d hd => hj d (mem_range.mp hd)
    have hd := min_le_left (2^h) (n+1-2^h*j)
    unfold subtreeThrough at *
    rw [sum_range_succ,e,pow_succ]
    have := Nat.two_pow_pos h
    change layerWidth n j h ≤ 2^h at hd
    omega
  have hl := bounds (2*i) fun d hd => (low d hd).1
  have hr := bounds (2*i+1) fun d hd => (low d hd).2
  obtain ⟨hl,hu⟩ := hl
  obtain ⟨hr,hv⟩ := hr
  rw [el] at hl hu
  rw [er] at hr hv
  refine ⟨?_,hl,hr,hu,hv⟩
  change subtreeThrough n i (Nat.log 2 (n/i)+1) = _
  rw [hh,subtreeThrough_step hin,el,er]

theorem child_size {n i c : ℕ} (hi : 1 ≤ i) (hc : Child i c) :
    3 * subtreeSize n c ≤ 2 * subtreeSize n i := by
  let d := Nat.log 2 (n/i)
  cases e : d with
  | zero =>
    have h : n/i < 2 := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/i)
      change Nat.log 2 (n/i) = 0 at e
      rw [e] at hh
      simpa using hh
    have ht := (Nat.div_lt_iff_lt_mul hi).mp h
    have hout : n < c := by unfold Child at hc; omega
    have hdiv : n/c = 0 := Nat.div_eq_of_lt hout
    simp [subtreeSize,subtreeThrough,hdiv,layerWidth,show n+1-c = 0 by omega]
  | succ d =>
    have H := child_sizes_aux hi e
    unfold Child at hc
    rw [pow_succ] at H
    have hs := Nat.two_pow_pos d
    rcases hc with rfl|rfl <;> omega


theorem subtree_height_bound {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) :
    Nat.log 2 (n/i) ≤ Nat.log 2 (subtreeSize n i) := by
  let h := Nat.log 2 (n/i)
  have he : 2^h*i ≤ n := (Nat.le_div_iff_mul_le hi).mp
    (Nat.pow_log_le_self _ (Nat.div_pos hn hi).ne')
  have lower (d : ℕ) (hd : d < h) : layerWidth n i d = 2^d := by
    have e : 2^d*(i+1) ≤ n := calc
      _ ≤ 2^d*(2*i) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(d+1)*i := by rw [pow_succ,Nat.mul_assoc]
      _ ≤ 2^h*i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := he
    rw [Nat.mul_add,Nat.mul_one] at e
    unfold layerWidth
    omega
  have last : 1 ≤ layerWidth n i h := by
    unfold layerWidth
    have := Nat.two_pow_pos h
    omega
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  change 2^h ≤ subtreeThrough n i (h+1)
  unfold subtreeThrough
  rw [sum_range_succ, show (∑ d ∈ range h, layerWidth n i d) = 2^h-1 by
    rw [← powers h]
    exact sum_congr rfl fun d hd => lower d (mem_range.mp hd)]
  have := Nat.two_pow_pos h
  omega

theorem swaps_size {α : Type*} [LinearOrder α] {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n)
    (A : ℕ → α) : (sift n i A).2 ≤ Nat.log 2 (subtreeSize n i) :=
  (swaps_height hi hn A).trans (subtree_height_bound hi hn)

theorem descends_from_layer {i j : ℕ} (h : Descends i j) :
    ∃ d, Layer i d j := by
  induction h with
  | root => exact ⟨0,(layer_zero _ _).mpr rfl⟩
  | @step j hj h ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨d+1,(layer_step i d j).mpr hd⟩

theorem layer_unique {i d e j : ℕ} (hi : 1 ≤ i)
    (hd : Layer i d j) (he : Layer i e j) : d = e := by
  have stop {a b : ℕ} (h : a < b) (ha : Layer i a j) (hb : Layer i b j) : False := by
    have hbound : 2^a*(i+1) ≤ 2^b*i := calc
      _ ≤ 2^a*(2*i) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(a+1)*i := by rw [pow_succ,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact (ha.2.trans_le (hbound.trans hb.1)).false
  rcases lt_trichotomy d e with h|h|h
  · exact (stop h hd he).elim
  · exact h
  · exact (stop h he hd).elim

open Classical in
theorem subtree_card (n i : ℕ) (hi : 1 ≤ i) :
    ((range (n+1)).filter (Descends i)).card = subtreeSize n i := by
  let h := Nat.log 2 (n/i) + 1
  let s (d : ℕ) := (range (n+1)).filter (Layer i d)
  have union : (range h).biUnion s = (range (n+1)).filter (Descends i) := by
    ext j
    simp only [mem_biUnion, mem_filter, mem_range, s]
    constructor
    · rintro ⟨d,_,hj,hd⟩
      exact ⟨hj,layer_ancestor hi hd⟩
    · rintro ⟨hj,hd⟩
      obtain ⟨d,hr⟩ := descends_from_layer hd
      have hh : 2^d ≤ n/i := (Nat.le_div_iff_mul_le hi).mpr (hr.1.trans (by omega))
      use d
      have le := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
      exact ⟨by change d < Nat.log 2 (n/i)+1; omega, hj, hr⟩
  rw [← union, card_biUnion]
  · unfold subtreeSize subtreeThrough
    exact sum_congr rfl fun d _ => layerWidth_card n i d
  · intro d _ e _ hne
    exact disjoint_left.mpr fun j hd he =>
      hne (layer_unique hi (mem_filter.mp hd).2 (mem_filter.mp he).2)

end CLRS.Heap.Build
