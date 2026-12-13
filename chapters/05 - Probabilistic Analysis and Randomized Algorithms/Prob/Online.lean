import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Basic

/-! # On-line hiring (§5.4.4)

An interview order assigns each position a distinct rank. The algorithm
uses zero-based indices, so the first eligible position has index k.
It takes the first rank beating every one in the initial block, with
the final candidate as fallback.
-/
namespace CLRS.Prob.Online
open Finset Equiv
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

variable {n k i : ℕ}
def front (n k : ℕ) := univ.filter (fun j : Fin n => j.val < k)

@[simp] theorem mem_front {j : Fin n} : j ∈ front n k ↔ j.val < k := by simp [front]

theorem card_front (h : k ≤ n) : (front n k).card = k := by
  rw [front, card_filter, Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0)]
  have he : (range n).filter (fun j => j < k) = range k := by
    ext x; simp; omega
  rw [← sum_filter, he, sum_const, card_range, smul_eq_mul, mul_one]

theorem front_mono (h : k ≤ i) : front n k ⊆ front n i := by
  intro j hj
  exact mem_front.mpr ((mem_front.mp hj).trans_le h)

variable [NeZero n]

theorem front_nonempty (n : ℕ) [NeZero n] (hk : 0 < k) : (front n k).Nonempty :=
  ⟨0,mem_front.mpr hk⟩

/-- Position of the maximum of the first k scores. The zero branch
merely makes the function total. -/
def best (p : Order n) (k : ℕ) : Fin n :=
  if h : 0 < k then
    p.symm (((front n k).image p).max' (image_nonempty.mpr (front_nonempty n h)))
  else 0

theorem best_spec (p : Order n) (hk : 0 < k) :
    best p k ∈ front n k ∧ ∀ j ∈ front n k, p j ≤ p (best p k) := by
  rw [best,dif_pos hk]
  constructor
  · obtain ⟨j,hj,e⟩ := mem_image.mp
      (max'_mem ((front n k).image p) (image_nonempty.mpr (front_nonempty n hk)))
    rwa [← e, p.symm_apply_apply]
  · intro j hj
    rw [p.apply_symm_apply]
    exact le_max' _ _ (mem_image_of_mem _ hj)

theorem best_iff (p : Order n) (hk : 0 < k) (j : Fin n) :
    best p k = j ↔ j ∈ front n k ∧ ∀ t ∈ front n k, p t ≤ p j := by
  constructor
  · rintro rfl; exact best_spec p hk
  · rintro ⟨hj,h⟩
    exact p.injective (le_antisymm (h _ (best_spec p hk).1) ((best_spec p hk).2 j hj))

def eligible (p : Order n) (k : ℕ) :=
  univ.filter fun i : Fin n => k ≤ i.val ∧ ∀ j ∈ front n k, p j < p i

def last (n : ℕ) [NeZero n] : Fin n := ⟨n-1, by have := NeZero.pos n; omega⟩

def hire (p : Order n) (k : ℕ) : Fin n :=
  if h : (eligible p k).Nonempty then (eligible p k).min' h else last n

omit [NeZero n] in
@[simp] theorem mem_eligible {p : Order n} {j : Fin n} :
    j ∈ eligible p k ↔ k ≤ j.val ∧ ∀ t ∈ front n k, p t < p j := by simp [eligible]

theorem hire_spec (p : Order n) (k : ℕ) :
    (hire p k ∈ eligible p k ∧ ∀ j ∈ eligible p k, hire p k ≤ j) ∨
    (eligible p k = ∅ ∧ hire p k = last n) := by
  unfold hire
  split
  · next h => exact Or.inl ⟨min'_mem _ h, fun j hj => min'_le _ j hj⟩
  · next h => exact Or.inr ⟨not_nonempty_iff_eq_empty.mp h,rfl⟩

theorem after_cutoff (p : Order n) (h : k < n) : k ≤ (hire p k).val := by
  rcases hire_spec p k with ⟨hm,_⟩ | ⟨_,he⟩
  · exact (mem_eligible.mp hm).1
  · rw [he]; simp [last]; omega

/-- No earlier eligible candidate iff the highest earlier score
was attained during the initial interviews. -/
theorem skipped_iff (p : Order n) (hk : 0 < k) (hi : k ≤ i) :
    (∀ j ∈ eligible p k, i ≤ j.val) ↔ best p i ∈ front n k := by
  obtain ⟨hm,hmax⟩ := best_spec p (hk.trans_le hi)
  constructor
  · intro h
    by_contra he
    have hc : best p i ∈ eligible p k := by
      refine mem_eligible.mpr ⟨le_of_not_gt (he ∘ mem_front.mpr), ?_⟩
      intro j hj
      exact lt_of_le_of_ne (hmax _ (front_mono hi hj)) (fun e => he (p.injective e ▸ hj))
    exact not_le_of_gt (mem_front.mp hm) (h _ hc)
  · intro h j hj
    exact le_of_not_gt (fun e =>
      not_le_of_gt ((mem_eligible.mp hj).2 _ h) (hmax _ (mem_front.mpr e)))

theorem success_iff (p : Order n) (hk : 0 < k) (hkn : k < n) (j : Fin n)
    (hj : best p n = j) :
    hire p k = j ↔ k ≤ j.val ∧ best p j.val ∈ front n k := by
  by_cases h : k ≤ j.val
  · have hm : j ∈ eligible p k := by
      refine mem_eligible.mpr ⟨h,fun t ht => ?_⟩
      have ha := ((best_iff p (hk.trans hkn) j).mp hj).2 t (mem_front.mpr t.isLt)
      exact lt_of_le_of_ne ha (fun e => not_le_of_gt (mem_front.mp ht) (p.injective e ▸ h))
    rw [and_iff_right h, ← skipped_iff p hk h]
    rcases hire_spec p k with ⟨ha,hb⟩ | ⟨e,_⟩
    · constructor
      · intro e a ha'
        rw [← e]
        exact hb a ha'
      · intro g
        exact le_antisymm (hb j hm) (g _ ha)
    · simp [e] at hm
  · simp [h]
    intro e
    exact h (e ▸ after_cutoff p hkn)

omit [NeZero n] in
private theorem swap_mem {a b j : Fin n} (ha : a ∈ front n k) (hb : b ∈ front n k)
    (hj : j ∈ front n k) : swap a b j ∈ front n k := by
  by_cases h : j = a
  · simpa only [h,swap_apply_left] using hb
  by_cases h' : j = b
  · simpa only [h',swap_apply_right] using ha
  rw [swap_apply_of_ne_of_ne h h']
  exact hj

theorem swap_best (p : Order n) {a b : Fin n} (hk : 0 < k)
    (ha : a ∈ front n k) (hb : b ∈ front n k) :
    best (p * swap a b) k = swap a b (best p k) := by
  rw [best_iff _ hk]
  obtain ⟨hm,hmax⟩ := best_spec p hk
  refine ⟨swap_mem ha hb hm, fun t ht => ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_self]
  exact hmax _ (swap_mem ha hb ht)

end CLRS.Prob.Online
