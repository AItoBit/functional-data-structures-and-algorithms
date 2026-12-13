import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Chapter 2, §§2.1, 2.2, 2.7 and 2.8, and Exercise 2.1. -/

namespace FunctionalDataStructures.Sorting

universe u v
variable {α : Type u} {κ : Type v}

section Specification

variable [LinearOrder α]

/-- Every element is at most every element to its right. -/
abbrev Sorted (xs : List α) : Prop := xs.Pairwise (· ≤ ·)

def IsSorting (sort : List α → List α) : Prop :=
  ∀ xs, Sorted (sort xs) ∧ ((sort xs : List α) : Multiset α) = xs

theorem sorted_perm_unique {xs ys : List α}
    (hx : Sorted xs) (hy : Sorted ys) (hp : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    cases ys with
    | nil => cases hp.length_eq
    | cons y ys =>
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      have hxy : x ∈ y :: ys := hp.mem_iff.mp (by simp)
      have hyx : y ∈ x :: xs := hp.mem_iff.mpr (by simp)
      have le_of_mem {a b : α} {bs : List α}
          (h : ∀ c ∈ bs, b ≤ c) (hm : a ∈ b :: bs) : b ≤ a := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact le_rfl
        · exact h a hm
      have heq : x = y := le_antisymm (le_of_mem hx'.1 hyx) (le_of_mem hy'.1 hxy)
      subst y
      exact congrArg (List.cons x) (ih hx'.2 hy'.2 ((List.perm_cons x).mp hp))

/-- Theorem 2.9. -/
theorem sorting_unique {xs ys : List α} (hx : Sorted xs) (hy : Sorted ys)
    (h : (xs : Multiset α) = ys) : xs = ys :=
  sorted_perm_unique hx hy (Multiset.coe_eq_coe.mp h)

/-- Corollary 2.10. -/
theorem sorting_ext {f g : List α → List α} (hf : IsSorting f) (hg : IsSorting g) :
    f = g := by
  funext xs
  exact sorting_unique (hf xs).1 (hg xs).1 ((hf xs).2.trans (hg xs).2.symm)

end Specification

/-- With a comparator that identifies distinct elements, sorted permutations may differ. -/
example :
    ([false, true] : List Bool).Pairwise (fun _ _ => True) ∧
    ([true, false] : List Bool).Pairwise (fun _ _ => True) ∧
    ([false, true] : List Bool).Perm [true, false] ∧
    [false, true] ≠ [true, false] := by
  refine ⟨by simp, by simp, List.Perm.swap true false [], by decide⟩

section Insertion

variable [LinearOrder κ] (key : α → κ)

/-- Insertion before the first element with greater or equal key. -/
def insort1Key (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insort1Key x ys

def insortKey : List α → List α
  | [] => []
  | x :: xs => insort1Key key x (insortKey xs)

theorem insort1Key_perm (x : α) (xs : List α) :
    (insort1Key key x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insort1Key]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem insortKey_perm (xs : List α) : (insortKey key xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insort1Key_perm key x _).trans (ih.cons x)

theorem insort1Key_multiset (x : α) (xs : List α) :
    (insort1Key key x xs : Multiset α) = {x} + (xs : Multiset α) := by
  rw [Multiset.coe_eq_coe.mpr (insort1Key_perm key x xs)]
  simp

theorem insortKey_multiset (xs : List α) :
    (insortKey key xs : Multiset α) = xs :=
  Multiset.coe_eq_coe.mpr (insortKey_perm key xs)

theorem mem_insort1Key (x y : α) (xs : List α) :
    y ∈ insort1Key key x xs ↔ y = x ∨ y ∈ xs :=
  (insort1Key_perm key x xs).mem_iff.trans List.mem_cons

abbrev KeySorted (xs : List α) : Prop := xs.Pairwise (fun a b => key a ≤ key b)

theorem insort1Key_sorted (x : α) (xs : List α) (h : KeySorted key xs) :
    KeySorted key (insort1Key key x xs) := by
  induction xs with
  | nil => simp [insort1Key, KeySorted]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp h
    rw [insort1Key]
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact le_trans hxy (hy.1 z hz)
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hy.2⟩
      intro z hz
      rcases (mem_insort1Key key x z ys).mp hz with rfl | hz
      · exact le_of_lt (lt_of_not_ge hxy)
      · exact hy.1 z hz

theorem sublist_insort1Key (x : α) (xs : List α) :
    xs.Sublist (insort1Key key x xs) := by
  induction xs with
  | nil => exact List.nil_sublist _
  | cons y ys ih =>
    rw [insort1Key]
    split
    · exact List.Sublist.cons _ (List.Sublist.refl _)
    · exact List.Sublist.cons₂ _ ih

theorem insort1Key_sorted_iff (x : α) (xs : List α) :
    KeySorted key (insort1Key key x xs) ↔ KeySorted key xs :=
  ⟨fun h => h.sublist (sublist_insort1Key key x xs), insort1Key_sorted key x xs⟩

theorem insortKey_sorted (xs : List α) : KeySorted key (insortKey key xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insort1Key_sorted key x _ ih

theorem insortKey_sorted_map (xs : List α) : Sorted ((insortKey key xs).map key) :=
  List.pairwise_map.mpr (insortKey_sorted key xs)

theorem length_insort1Key (x : α) (xs : List α) :
    (insort1Key key x xs).length = xs.length + 1 :=
  (insort1Key_perm key x xs).length_eq

theorem length_insortKey (xs : List α) : (insortKey key xs).length = xs.length :=
  (insortKey_perm key xs).length_eq

theorem insort1Key_eq_cons (x : α) (xs : List α) (h : ∀ y ∈ xs, key x ≤ key y) :
    insort1Key key x xs = x :: xs := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [insort1Key, h y (by simp)]

theorem filter_insort1Key_of_not (p : α → Bool) (x : α) (xs : List α) (h : ¬ p x) :
    (insort1Key key x xs).filter p = xs.filter p := by
  induction xs with
  | nil => simp [insort1Key, h]
  | cons y ys ih =>
    rw [insort1Key]
    split <;> simp [List.filter_cons, h, ih]

theorem filter_insort1Key_of_yes (p : α → Bool) (x : α) (xs : List α)
    (hx : p x) (hs : KeySorted key xs) :
    (insort1Key key x xs).filter p = insort1Key key x (xs.filter p) := by
  induction xs with
  | nil => simp [insort1Key, hx]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp hs
    by_cases hxy : key x ≤ key y
    · rw [insort1Key, if_pos hxy]
      have hle : ∀ z ∈ (y :: ys).filter p, key x ≤ key z := by
        intro z hz
        rcases List.mem_cons.mp (List.mem_filter.mp hz).1 with rfl | hz
        · exact hxy
        · exact le_trans hxy (hy.1 z hz)
      rw [insort1Key_eq_cons key x _ hle]
      simp [hx]
    · rw [insort1Key, if_neg hxy]
      by_cases hp : p y
      · simp [hp, insort1Key, hxy, ih hy.2]
      · simp [hp, ih hy.2]

/-- Lemma 2.11. Each key's filtered subsequence retains its original order. -/
theorem insortKey_stable (k : κ) (xs : List α) :
    (insortKey key xs).filter (fun x => decide (key x = k)) =
      xs.filter (fun x => decide (key x = k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [insortKey]
    by_cases hk : key x = k
    · rw [filter_insort1Key_of_yes key _ _ _ (by simp [hk]) (insortKey_sorted key xs), ih]
      rw [insort1Key_eq_cons]
      · simp [hk]
      · intro y hy
        have hky : key y = k := of_decide_eq_true (List.mem_filter.mp hy).2
        rw [hk, hky]
    · rw [filter_insort1Key_of_not key _ _ _ (by simp [hk])]
      simp [hk, ih]

end Insertion

section InsertionCost

variable [LinearOrder α]

abbrev insort1 : α → List α → List α := insort1Key id
abbrev insort : List α → List α := insortKey id

theorem insort_spec : IsSorting (@insort α _) :=
  fun xs => ⟨insortKey_sorted id xs, insortKey_multiset id xs⟩

def Tinsort1 (x : α) : List α → Nat
  | [] => 1
  | y :: ys => (if x ≤ y then 0 else Tinsort1 x ys) + 1

def Tinsort : List α → Nat
  | [] => 1
  | x :: xs => Tinsort xs + Tinsort1 x (insort xs) + 1

theorem Tinsort1_positive (x : α) (xs : List α) : 1 ≤ Tinsort1 x xs := by
  cases xs <;> simp [Tinsort1]

theorem Tinsort1_le (x : α) (xs : List α) : Tinsort1 x xs ≤ xs.length + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [Tinsort1]
    split <;> simp only [List.length_cons] <;> omega

theorem Tinsort1_eq_one (x : α) (xs : List α) (h : ∀ y ∈ xs, x ≤ y) :
    Tinsort1 x xs = 1 := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [Tinsort1, h y (by simp)]

theorem Tinsort1_eq_max (x : α) (xs : List α) (h : ∀ y ∈ xs, y < x) :
    Tinsort1 x xs = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [Tinsort1, not_le_of_gt (h y (by simp)), ih (fun z hz => h z (by simp [hz]))]

theorem Tinsort_best_lower (xs : List α) : 2 * xs.length + 1 ≤ Tinsort xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := Tinsort1_positive x (insort xs)
    simp only [Tinsort, List.length_cons]
    omega

theorem Tinsort_sorted (xs : List α) (h : Sorted xs) :
    Tinsort xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hs := List.pairwise_cons.mp h
    have hc : Tinsort1 x (insort xs) = 1 :=
      Tinsort1_eq_one x _ (fun y hy => hs.1 y ((insortKey_perm id xs).mem_iff.mp hy))
    simp only [Tinsort, List.length_cons, hc, ih hs.2]
    omega

theorem Tinsort_double_le (xs : List α) :
    2 * Tinsort xs ≤ (xs.length + 1) * (xs.length + 2) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hc := Tinsort1_le x (insort xs)
    rw [length_insortKey] at hc
    simp only [Tinsort, List.length_cons, Nat.mul_add, Nat.add_mul] at ih ⊢
    omega

/-- Lemma 2.1. -/
theorem Tinsort_quadratic (xs : List α) : Tinsort xs ≤ (xs.length + 1) ^ 2 := by
  have h := Tinsort_double_le xs
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at h ⊢
  omega

theorem Tinsort_worst_upper (xs : List α) :
    Tinsort xs ≤ (xs.length + 1) * (xs.length + 2) / 2 := by
  have h := Tinsort_double_le xs
  omega

end InsertionCost

theorem Tinsort_reverse_range_double (n : Nat) :
    2 * Tinsort (List.range n).reverse = (n + 1) * (n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrev : (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
      rw [List.range_succ, List.reverse_append]
      rfl
    rw [hrev, Tinsort]
    have hc : Tinsort1 n (insort (List.range n).reverse) = n + 1 := by
      rw [Tinsort1_eq_max]
      · rw [length_insortKey, List.length_reverse, List.length_range]
      · intro y hy
        exact List.mem_range.mp (List.mem_reverse.mp ((insortKey_perm id _).mem_iff.mp hy))
    rw [hc]
    simp only [Nat.mul_add, Nat.add_mul] at ih ⊢
    omega

theorem Tinsort_reverse_range (n : Nat) :
    Tinsort (List.range n).reverse = (n + 1) * (n + 2) / 2 := by
  have h := Tinsort_reverse_range_double n
  omega

end FunctionalDataStructures.Sorting
