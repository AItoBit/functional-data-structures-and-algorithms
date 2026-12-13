import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Basic

/-! # Binary heap geometry and §6.1 -/

namespace CLRS.Heap.Geometry

def parent (i : ℕ) := i / 2
def left (i : ℕ) := 2 * i
def right (i : ℕ) := 2 * i + 1
def height (n : ℕ) := Nat.log 2 n

theorem parent_left (i : ℕ) : parent (left i) = i := by simp [parent,left]
theorem parent_right (i : ℕ) : parent (right i) = i := by unfold parent right; omega

theorem height_range {n h : ℕ} (hn : 0 < n) :
    height n = h ↔ 2^h ≤ n ∧ n ≤ 2^(h+1)-1 := by
  constructor
  · intro hh
    subst h
    exact ⟨Nat.pow_log_le_self _ hn.ne', by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      unfold height
      omega⟩
  · intro ⟨lo,hi⟩
    unfold height
    apply le_antisymm
    · by_contra! e
      have b := (Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ Nat.log 2 n by omega)).trans
        (Nat.pow_log_le_self 2 hn.ne')
      omega
    · by_contra! e
      have b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 n + 1 ≤ h by omega))
      omega

theorem height_endpoints (h : ℕ) :
    height (2^h) = h ∧ height (2^(h+1)-1) = h := by
  have hp := Nat.two_pow_pos h
  have he : 2^(h+1) = 2^h * 2 := rfl
  exact ⟨(height_range hp).mpr ⟨le_rfl,by omega⟩,
    (height_range (by omega)).mpr ⟨by omega,le_rfl⟩⟩

def MaxHeap {α : Type*} [LE α] (a : ℕ → α) (n : ℕ) : Prop :=
  ∀ i, 2 ≤ i → i ≤ n → a i ≤ a (parent i)

def MinHeap {α : Type*} [LE α] (a : ℕ → α) (n : ℕ) : Prop :=
  ∀ i, 2 ≤ i → i ≤ n → a (parent i) ≤ a i

/-- The reflexive ancestor relation obtained by following parent links. -/
inductive Descends (root : ℕ) : ℕ → Prop
  | root : Descends root root
  | step {i : ℕ} : 2 ≤ i → Descends root (parent i) → Descends root i

theorem subtree_max {α : Type*} [Preorder α] {a : ℕ → α} {n r i : ℕ}
    (heap : MaxHeap a n) (desc : Descends r i) (hi : i ≤ n) : a i ≤ a r := by
  induction desc with
  | root => exact le_rfl
  | @step i hp _ ih =>
    exact (heap i hp hi).trans (ih (by unfold parent; omega))

def Leaf (n i : ℕ) : Prop := 1 ≤ i ∧ i ≤ n ∧ n < left i ∧ n < right i

theorem leaves (n i : ℕ) : Leaf n i ↔ n/2 < i ∧ i ≤ n := by
  unfold Leaf left right
  omega

theorem minimum_leaf {α : Type*} [PartialOrder α] {a : ℕ → α} {n i : ℕ}
    (heap : MaxHeap a n) (distinct : Set.InjOn a (Set.Icc 1 n))
    (hi : 1 ≤ i) (hin : i ≤ n) (least : ∀ j, 1 ≤ j → j ≤ n → a i ≤ a j) :
    Leaf n i := by
  rw [leaves]
  refine ⟨?_,hin⟩
  by_contra! h
  have l : left i ≤ n := by unfold left; omega
  have lg : 2 ≤ left i := by unfold left; omega
  have e := (least (left i) (by omega) l).antisymm (by
    simpa only [parent_left] using heap (left i) lg l)
  have link := distinct (show i ∈ Set.Icc 1 n from ⟨hi,hin⟩)
    (show left i ∈ Set.Icc 1 n from ⟨by omega,l⟩) e
  unfold left at link
  omega

theorem sorted_min_heap {α : Type*} [Preorder α] {a : ℕ → α} {n : ℕ}
    (sorted : Monotone a) : MinHeap a n :=
  fun i _ _ => sorted (by unfold parent; omega)

def sample (i : ℕ) : ℕ := [23,17,14,6,13,10,1,5,7,12][i-1]?.getD 0

theorem sample_violation : sample 9 = 7 ∧ sample (parent 9) = 6 := by decide

theorem sample_not_heap : ¬ MaxHeap sample 10 := by
  intro h
  have bad := h 9 (by decide) (by decide)
  rw [sample_violation.1,sample_violation.2] at bad
  omega

end CLRS.Heap.Geometry

namespace CLRS.Heap.Geometry

theorem root_ancestor {i : ℕ} (hi : 1 ≤ i) : Descends 1 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i = 1
    · subst i; exact .root
    · exact .step (by omega) (ih (parent i) (by unfold parent; omega) (by unfold parent; omega))

theorem global_max {α : Type*} [Preorder α] {a : ℕ → α} {n i : ℕ}
    (heap : MaxHeap a n) (hi : 1 ≤ i) (hin : i ≤ n) : a i ≤ a 1 :=
  subtree_max heap (root_ancestor hi) hin

theorem parent_cases {i : ℕ} :
    i = left (parent i) ∨ i = right (parent i) := by
  unfold left right parent
  omega

end CLRS.Heap.Geometry

namespace CLRS.Heap.Geometry

/-- Assign the chosen leaf zero and keep all other labels decreasing by index. -/
def minimumAt (n leaf i : ℕ) := if i = leaf then 0 else n+1-i

theorem any_leaf_can_be_minimum {n j : ℕ} (hj : Leaf n j) :
    MaxHeap (minimumAt n j) n ∧ Set.InjOn (minimumAt n j) (Set.Icc 1 n) ∧
      ∀ i, minimumAt n j j ≤ minimumAt n j i := by
  obtain ⟨hl,hu⟩ := (leaves n j).mp hj
  refine ⟨?_,?_,?_⟩
  · intro i h₂ hi
    have hp : parent i ≠ j := by unfold parent; omega
    unfold minimumAt
    rw [if_neg hp]
    split <;> unfold parent <;> omega
  · intro a ha b hb
    obtain ⟨_,ha⟩ := ha
    obtain ⟨_,hb⟩ := hb
    unfold minimumAt
    split <;> split <;> omega
  · intro i
    simp [minimumAt]

end CLRS.Heap.Geometry
