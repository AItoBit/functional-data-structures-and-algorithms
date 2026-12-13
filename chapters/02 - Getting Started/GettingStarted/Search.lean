import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Nodup

import GettingStarted.Merge
/-! CLRS Chapter 2 · Exercises 2.1-3, 2.2-3, 2.3-5, and 2.3-7. -/

namespace CLRS.GettingStarted

universe u

section LinearSearch

variable {α : Type u} [DecidableEq α]

/-- Search the uninspected suffix, keeping its starting index. Return the
first occurrence, or no index if the remaining list is exhausted. -/
def linearLoop (x : α) (start : Nat) : List α → Option Nat
  | [] => none
  | y :: ys => if x = y then some start else linearLoop x (start + 1) ys

def linearSearch (x : α) (xs : List α) : Option Nat := linearLoop x 0 xs

/-- All indices strictly before the cursor have been ruled out. -/
def LinearInvariant (x : α) (xs : List α) (cursor : Nat) : Prop :=
  ∀ i < cursor, xs[i]? ≠ some x

omit [DecidableEq α] in
theorem linearInvariant_init (x : α) (xs : List α) : LinearInvariant x xs 0 :=
  fun i hi => (Nat.not_lt_zero i hi).elim

omit [DecidableEq α] in
theorem linearInvariant_maintain {x : α} {xs : List α} {i : Nat}
    (h : LinearInvariant x xs i) (hmiss : xs[i]? ≠ some x) :
    LinearInvariant x xs (i + 1) := by
  intro j hj
  by_cases hji : j = i
  · simpa only [hji] using hmiss
  · exact h j (by omega)

omit [DecidableEq α] in
theorem linearInvariant_exit {x : α} {xs : List α}
    (h : LinearInvariant x xs xs.length) : x ∉ xs := by
  intro hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  exact h i hi (by simp [hi, he])

/-- The scan maintains the invariant until it returns an index or reaches the end. -/
theorem linearLoop_correct (x : α) (xs : List α) (start : Nat)
    (hs : start ≤ xs.length) (hprefix : LinearInvariant x xs start) :
    match linearLoop x start (xs.drop start) with
    | none => x ∉ xs
    | some i => LinearInvariant x xs i ∧ xs[i]? = some x := by
  induction n : xs.length - start using Nat.strong_induction_on generalizing start with
  | h n ih =>
    cases hdrop : xs.drop start with
    | nil =>
      have hlen := congrArg List.length hdrop
      simp only [List.length_drop, List.length_nil] at hlen
      simpa only [hdrop, linearLoop] using
        (linearInvariant_exit (show LinearInvariant x xs xs.length from by
          rwa [show xs.length = start by omega]))
    | cons y ys =>
      have hget : xs[start]? = some y := by
        have hhead := congrArg List.head? hdrop
        simpa [List.head?_drop] using hhead
      rw [linearLoop]
      by_cases hxy : x = y
      · subst y
        simpa [hget] using hprefix
      · rw [if_neg hxy]
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        have hnext : xs.drop (start + 1) = ys := by
          rw [← List.drop_drop, hdrop]
          rfl
        have hpre' := linearInvariant_maintain hprefix (show xs[start]? ≠ some x by
          simp [hget, Ne.symm hxy])
        have hr := ih (xs.length - (start + 1)) (by omega)
          (start := start + 1) (by omega) hpre' rfl
        simpa only [hnext] using hr

theorem linearSearch_correct (x : α) (xs : List α) :
    match linearSearch x xs with
    | none => x ∉ xs
    | some i => LinearInvariant x xs i ∧ xs[i]? = some x := by
  simpa only [List.drop_zero, linearSearch] using
    linearLoop_correct x xs 0 (Nat.zero_le _) (linearInvariant_init x xs)

def linearComparisons (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 1 else linearComparisons x ys + 1

theorem linearComparisons_missing (x : α) (xs : List α) (h : x ∉ xs) :
    linearComparisons x xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp [linearComparisons, h.1, ih h.2]

theorem linearComparisons_first (x : α) (xs : List α) (i : Nat)
    (h : xs[i]? = some x) (hpre : LinearInvariant x xs i) :
    linearComparisons x xs = i + 1 := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      have he : x = y := by simpa [eq_comm] using h
      simp [linearComparisons, he]
    | succ i =>
      have hne : x ≠ y := by
        have h₀ := hpre 0 (Nat.zero_lt_succ i)
        simpa [eq_comm] using h₀
      have htail : LinearInvariant x ys i := by
        intro j hj
        exact hpre (j + 1) (by omega)
      have hh := ih i (by simpa using h) htail
      simp [linearComparisons, hne, hh]

theorem linearComparisons_le_length (x : α) (xs : List α) :
    linearComparisons x xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => by_cases h : x = y <;> simp [linearComparisons, h, ih]

/-- Twice the total inspections over the uniformly likely successful positions.
The mean for positive length is therefore (n+1)/2. -/
theorem linearSuccessfulTotal (n : Nat) :
    2 * (∑ i ∈ Finset.range n, (i + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih ⊢
    omega

theorem linearComparisons_distinct (xs : List α) (hnd : xs.Nodup)
    (i : Nat) (hi : i < xs.length) : linearComparisons xs[i] xs = i + 1 := by
  apply linearComparisons_first _ _ i (List.getElem?_eq_getElem hi)
  intro j hj he
  apply List.nodup_iff_getElem?_ne_getElem?.mp hnd j i hj hi
  exact he.trans (List.getElem?_eq_getElem hi).symm

theorem linearWorst_attained (n : Nat) :
    linearComparisons (0 : Nat) (List.replicate n 1) = n := by
  rw [linearComparisons_missing _ _ (by simp)]
  simp

end LinearSearch

section BinarySearch

variable {α : Type u} [LinearOrder α]

/-- Array indices witness sortedness directly, so a midpoint read requires no
intermediate list traversal. -/
def ArraySorted (a : Array α) : Prop :=
  ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j]

def WindowHit (a : Array α) (x : α) (lo len idx : Nat) : Prop :=
  lo ≤ idx ∧ idx < lo + len ∧ a[idx]? = some x

structure SearchTrace where
  index : Option Nat
  probes : Nat
  deriving Repr

private def recordProbe (r : SearchTrace) : SearchTrace := ⟨r.index, r.probes + 1⟩

/-- Run binary search on a half-open interval using random-access reads.
Fuel is exhausted only when the caller provides too small a probe budget. -/
def binaryLoop (a : Array α) (x : α) : Nat → Nat → Nat → SearchTrace
  | 0, _, _ => ⟨none, 0⟩
  | fuel + 1, lo, len =>
    if len = 0 then ⟨none, 0⟩ else
    let mid := lo + len / 2
    match a[mid]? with
    | none => ⟨none, 0⟩
    | some y =>
      if x < y then recordProbe (binaryLoop a x fuel lo (len / 2))
      else if y < x then recordProbe (binaryLoop a x fuel (mid + 1) (len - len / 2 - 1))
      else ⟨some mid, 1⟩

/-- Exact worst-case number of probes on a window of this size. -/
def binaryProbeBound (len : Nat) : Nat := if len = 0 then 0 else len.log2 + 1

theorem binaryProbeBound_halve {len : Nat} (h : 0 < len) :
    binaryProbeBound len = binaryProbeBound (len / 2) + 1 := by
  unfold binaryProbeBound
  by_cases h₁ : len = 1
  · subst len
    simp [Nat.log2]
  · have h₂ : 2 ≤ len := by omega
    have hl : len.log2 = (len / 2).log2 + 1 := by
      conv_lhs => unfold Nat.log2
      rw [if_pos h₂]
    rw [if_neg (by omega), if_neg (by omega), hl]

theorem binaryProbeBound_mono {l r : Nat} (h : l ≤ r) :
    binaryProbeBound l ≤ binaryProbeBound r := by
  by_cases hl : l = 0
  · simp [binaryProbeBound, hl]
  · have hr : r ≠ 0 := by omega
    have hh := Nat.log2_self_le hl
    have hlog := (Nat.le_log2 hr).mpr (hh.trans h)
    simpa [binaryProbeBound, hl, hr] using hlog

def SearchCorrect (a : Array α) (x : α) (lo len : Nat) (r : SearchTrace) : Prop :=
  match r.index with
  | none => ∀ i, ¬ WindowHit a x lo len i
  | some i => WindowHit a x lo len i

private theorem correct_left {a : Array α} {x y : α} {lo len : Nat}
    (hs : ArraySorted a) (hm : lo + len / 2 < a.size)
    (ha : a[lo + len / 2] = y) (hx : x < y) (r : SearchTrace)
    (hc : SearchCorrect a x lo (len / 2) r) :
    SearchCorrect a x lo len (recordProbe r) := by
  cases r with
  | mk index probes =>
    cases index with
    | some i =>
      rcases hc with ⟨hl, hh, he⟩
      exact ⟨hl, by omega, he⟩
    | none =>
      intro i hi
      rcases hi with ⟨hl, hh, he⟩
      by_cases hi : i < lo + len / 2
      · exact hc i ⟨hl, hi, he⟩
      · obtain ⟨hib, hix⟩ := Array.getElem?_eq_some_iff.mp he
        have ht := hs (lo + len / 2) i hm hib (by omega)
        rw [ha, hix] at ht
        exact (not_le_of_gt hx) ht

private theorem correct_right {a : Array α} {x y : α} {lo len : Nat}
    (hs : ArraySorted a) (hn : 0 < len) (hm : lo + len / 2 < a.size)
    (ha : a[lo + len / 2] = y) (hx : y < x) (r : SearchTrace)
    (hc : SearchCorrect a x (lo + len / 2 + 1) (len - len / 2 - 1) r) :
    SearchCorrect a x lo len (recordProbe r) := by
  cases r with
  | mk index probes =>
    cases index with
    | some i =>
      rcases hc with ⟨hl, hh, he⟩
      exact ⟨by omega, by omega, he⟩
    | none =>
      intro i hi
      rcases hi with ⟨hl, hh, he⟩
      by_cases hi : lo + len / 2 < i
      · exact hc i ⟨by omega, by omega, he⟩
      · obtain ⟨hib, hix⟩ := Array.getElem?_eq_some_iff.mp he
        have ht := hs i (lo + len / 2) hib hm (by omega)
        rw [ha, hix] at ht
        exact (not_le_of_gt hx) ht

theorem binaryLoop_spec (a : Array α) (x : α) (hs : ArraySorted a)
    (fuel lo len : Nat) (hr : lo + len ≤ a.size) (hf : binaryProbeBound len ≤ fuel) :
    SearchCorrect a x lo len (binaryLoop a x fuel lo len) ∧
      (binaryLoop a x fuel lo len).probes ≤ binaryProbeBound len := by
  induction fuel generalizing lo len with
  | zero =>
    by_cases h : len = 0
    · subst len
      simp [binaryLoop, SearchCorrect, WindowHit, binaryProbeBound]
      omega
    · simp [binaryProbeBound, h] at hf
  | succ fuel ih =>
    by_cases h : len = 0
    · subst len
      simp [binaryLoop, SearchCorrect, WindowHit, binaryProbeBound]
      omega
    · have hmid : lo + len / 2 < a.size := by omega
      have hn : 0 < len := Nat.pos_of_ne_zero h
      have hspl := binaryProbeBound_halve hn
      have hlf : binaryProbeBound (len / 2) ≤ fuel := by omega
      have hadj : binaryProbeBound (len - len / 2 - 1) ≤ binaryProbeBound (len / 2) :=
        binaryProbeBound_mono (by omega)
      rw [binaryLoop, if_neg h]
      dsimp only
      rw [Array.getElem?_eq_getElem hmid]
      dsimp only
      split
      · rename_i hlt
        obtain ⟨hc, ht⟩ := ih lo (len / 2) (by omega) hlf
        refine ⟨correct_left hs hmid rfl hlt _ hc, ?_⟩
        simp only [recordProbe]
        omega
      · rename_i hlt
        split
        · rename_i hgt
          obtain ⟨hc, ht⟩ := ih (lo + len / 2 + 1) (len - len / 2 - 1)
            (by omega) (by omega)
          refine ⟨correct_right hs hn hmid rfl hgt _ hc, ?_⟩
          simp only [recordProbe]
          omega
        · rename_i hgt
          refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
          · rw [Array.getElem?_eq_getElem hmid]
            congr 1
            exact le_antisymm (le_of_not_gt hlt) (le_of_not_gt hgt)
          · show 1 ≤ binaryProbeBound len
            omega

def binarySearchRange (a : Array α) (x : α) (lo len : Nat) : SearchTrace :=
  binaryLoop a x (binaryProbeBound len) lo len

def binarySearch (a : Array α) (x : α) : Option Nat :=
  (binarySearchRange a x 0 a.size).index

theorem binarySearchRange_hit_iff (a : Array α) (x : α) (ha : ArraySorted a)
    (lo len : Nat) (h : lo + len ≤ a.size) :
    (binarySearchRange a x lo len).index.isSome ↔ ∃ i, WindowHit a x lo len i := by
  have hc := (binaryLoop_spec a x ha (binaryProbeBound len) lo len h le_rfl).1
  change SearchCorrect a x lo len (binarySearchRange a x lo len) at hc
  unfold SearchCorrect at hc
  split at hc
  · rename_i he
    simp only [he, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact hc
  · rename_i i he
    simp only [he, Option.isSome_some, true_iff]
    exact ⟨i, hc⟩

theorem binarySearch_correct (a : Array α) (x : α) (ha : ArraySorted a) :
    match binarySearch a x with
    | none => x ∉ a
    | some i => a[i]? = some x := by
  have hc := (binaryLoop_spec a x ha (binaryProbeBound a.size) 0 a.size (by simp) le_rfl).1
  unfold binarySearch
  change SearchCorrect a x 0 a.size (binarySearchRange a x 0 a.size) at hc
  unfold SearchCorrect at hc
  split at hc
  · intro hx
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hx
    have hsize := (Array.getElem?_eq_some_iff.mp hi).1
    exact hc i ⟨Nat.zero_le _, by simpa using hsize, hi⟩
  · exact hc.2.2

theorem binarySearchRange_probes (a : Array α) (x : α) (ha : ArraySorted a)
    (lo len : Nat) (h : lo + len ≤ a.size) :
    (binarySearchRange a x lo len).probes ≤ binaryProbeBound len :=
  (binaryLoop_spec a x ha (binaryProbeBound len) lo len h le_rfl).2

/-- If the target is smaller than every entry, every probe follows the
larger, left-hand window and the bound is attained. -/
theorem binaryLoop_probes_of_small (a : Array α) (x : α)
    (hsmall : ∀ i (hi : i < a.size), x < a[i]) (fuel lo len : Nat)
    (hr : lo + len ≤ a.size) (hf : binaryProbeBound len ≤ fuel) :
    (binaryLoop a x fuel lo len).probes = binaryProbeBound len := by
  induction fuel generalizing lo len with
  | zero =>
    by_cases h : len = 0
    · simp [binaryLoop, binaryProbeBound, h]
    · simp [binaryProbeBound, h] at hf
  | succ fuel ih =>
    by_cases h : len = 0
    · simp [binaryLoop, binaryProbeBound, h]
    · have hmid : lo + len / 2 < a.size := by omega
      have hspl := binaryProbeBound_halve (Nat.pos_of_ne_zero h)
      have hlf : binaryProbeBound (len / 2) ≤ fuel := by omega
      rw [binaryLoop, if_neg h]
      dsimp only
      rw [Array.getElem?_eq_getElem hmid]
      dsimp only
      rw [if_pos (hsmall _ hmid), recordProbe, ih lo (len / 2) (by omega) hlf, hspl]

end BinarySearch

theorem binarySearch_worst_case_attained (n : Nat) :
    (binarySearchRange (Array.replicate n (1 : Nat)) 0 0 n).probes = binaryProbeBound n := by
  apply binaryLoop_probes_of_small
  · intro i hi
    simp
  · simp
  · exact le_rfl

section TwoSum

/-- Two distinct positions, expressed by the negation of the pairwise
condition that no pair sums to the target. For a set representation,
the input list can additionally be required to have no duplicates. -/
def HasTwoSum (target : Int) (xs : List Int) : Prop :=
  ¬ xs.Pairwise (fun a b => a + b ≠ target)

theorem hasTwoSum_iff_indices (target : Int) (xs : List Int) :
    HasTwoSum target xs ↔
      ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
        i < j ∧ xs[i] + xs[j] = target := by
  classical
  unfold HasTwoSum
  rw [List.pairwise_iff_getElem]
  push_neg
  tauto

private theorem toArray_sorted {α : Type u} [LinearOrder α] {xs : List α}
    (hs : xs.Pairwise (· ≤ ·)) : ArraySorted xs.toArray := by
  intro i j hi hj hij
  rcases Nat.eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hs) i j hi hj hij

private def sumAt (a : Array Int) (target : Int) (i : Nat) : SearchTrace :=
  match a[i]? with
  | none => ⟨none, 0⟩
  | some x => binarySearchRange a (target - x) (i + 1) (a.size - i - 1)

private def twoSumScan (a : Array Int) (target : Int) : List Nat → Bool × Nat
  | [] => (false, 0)
  | i :: is =>
    let r := sumAt a target i
    if r.index.isSome then (true, r.probes + 1)
    else
      let tail := twoSumScan a target is
      (tail.1, tail.2 + r.probes + 1)

private theorem twoSumScan_found (a : Array Int) (target : Int) (is : List Nat) :
    (twoSumScan a target is).1 = true ↔ ∃ i ∈ is, (sumAt a target i).index.isSome := by
  induction is with
  | nil => simp [twoSumScan]
  | cons i is ih =>
    by_cases h : (sumAt a target i).index.isSome
    · simp [twoSumScan, h]
    · simp [twoSumScan, h, ih]

private theorem sumAt_correct (xs : List Int) (hs : ArraySorted xs.toArray)
    (target : Int) (i : Nat) (hi : i < xs.length) :
    (sumAt xs.toArray target i).index.isSome ↔
      ∃ (j : Nat) (hj : j < xs.length), i < j ∧ xs[i] + xs[j] = target := by
  have ha : i < xs.toArray.size := hi
  simp only [sumAt, Array.getElem?_eq_getElem ha, List.getElem_toArray, List.size_toArray]
  rw [binarySearchRange_hit_iff _ _ hs _ _ (by simp; omega)]
  constructor
  · rintro ⟨j, hlow, hhigh, hj⟩
    have hj' : j < xs.length := by omega
    have he : xs[j] = target - xs[i] := by
      simpa only [List.getElem?_toArray, List.getElem?_eq_getElem hj', Option.some.injEq] using hj
    exact ⟨j, hj', by omega, by omega⟩
  · rintro ⟨j, hj, hlt, he⟩
    refine ⟨j, by omega, by omega, ?_⟩
    have hx : xs[j] = target - xs[i] := by omega
    simp [hj, hx]

private theorem twoSum_sorted_correct (xs : List Int) (hs : xs.Pairwise (· ≤ ·)) (target : Int) :
    (twoSumScan xs.toArray target (List.range xs.length)).1 = true ↔ HasTwoSum target xs := by
  rw [twoSumScan_found, hasTwoSum_iff_indices]
  constructor
  · rintro ⟨i, hi, hfound⟩
    have hi' := List.mem_range.mp hi
    obtain ⟨j, hj, hlt, he⟩ := (sumAt_correct xs (toArray_sorted hs) target i hi').mp hfound
    exact ⟨i, j, hi', hj, hlt, he⟩
  · rintro ⟨i, j, hi, hj, hlt, he⟩
    exact ⟨i, List.mem_range.mpr hi,
      (sumAt_correct xs (toArray_sorted hs) target i hi).mpr ⟨j, hj, hlt, he⟩⟩

/-- Merge-sort once, then search the suffix after each position for the
complement. Suffixes are views by index, so no suffix is copied. -/
def twoSum (target : Int) (xs : List Int) : Bool :=
  let sorted := msort xs
  (twoSumScan sorted.toArray target (List.range sorted.length)).1

theorem twoSum_correct (target : Int) (xs : List Int) :
    twoSum target xs = true ↔ HasTwoSum target xs := by
  rw [twoSum, twoSum_sorted_correct _ (msort_sorted xs)]
  unfold HasTwoSum
  exact not_congr ((msort_perm xs).pairwise_iff (fun h => by simpa [add_comm] using h))

private theorem sumAt_probes (a : Array Int) (ha : ArraySorted a) (target : Int) (i : Nat) :
    (sumAt a target i).probes ≤ binaryProbeBound a.size := by
  unfold sumAt
  split
  · exact Nat.zero_le _
  · rename_i x h
    have hi := (Array.getElem?_eq_some_iff.mp h).1
    exact (binarySearchRange_probes _ _ ha _ _ (by omega)).trans (binaryProbeBound_mono (by omega))

private theorem scan_probes (a : Array Int) (ha : ArraySorted a) (target : Int) (is : List Nat) :
    (twoSumScan a target is).2 ≤ is.length * (binaryProbeBound a.size + 1) := by
  induction is with
  | nil => simp [twoSumScan]
  | cons i is ih =>
    have h := sumAt_probes a ha target i
    simp only [twoSumScan]
    split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

/-- A unit-cost count for comparisons, probes, scan steps, and the two linear
setup passes (array conversion and index-list construction). -/
def twoSumCost (target : Int) (xs : List Int) : Nat :=
  let sorted := msort xs
  Cmsort xs + 2 * xs.length + (twoSumScan sorted.toArray target (List.range sorted.length)).2

theorem twoSum_cost_le (target : Int) (xs : List Int) :
    twoSumCost target xs ≤ xs.length * (Nat.clog 2 xs.length + binaryProbeBound xs.length + 3) := by
  have hm := Cmsort_le_clog xs
  have hn := (msort_perm xs).length_eq
  have h := scan_probes _ (toArray_sorted (msort_sorted xs)) target (List.range (msort xs).length)
  simp only [List.length_range, List.size_toArray, hn, Nat.mul_add, Nat.mul_one] at h
  simp only [twoSumCost, hn, Nat.mul_add]
  omega

theorem twoSum_cost_ge (target : Int) (xs : List Int) :
    xs.length * Nat.log 2 xs.length ≤ 3 * twoSumCost target xs := by
  have hm := Cmsort_ge_log xs
  simp only [twoSumCost, Nat.mul_add]
  omega

/-- Explicit comparison-growth constants for the full two-sum algorithm.
The floor logarithm is positive whenever n is at least two. -/
theorem twoSum_cost_theta (target : Int) (xs : List Int) (hn : 2 ≤ xs.length) :
    xs.length * xs.length.log2 ≤ 3 * twoSumCost target xs ∧
      twoSumCost target xs ≤ 7 * (xs.length * xs.length.log2) := by
  refine ⟨by simpa only [Nat.log2_eq_log_two] using twoSum_cost_ge target xs, ?_⟩
  let n := xs.length
  have hc : Nat.clog 2 n ≤ n.log2 + 1 :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (Nat.lt_log2_self (n := n)).le
  have hb : binaryProbeBound n = n.log2 + 1 := by simp [binaryProbeBound, show n ≠ 0 by omega]
  have hp : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  calc
    twoSumCost target xs ≤ n * (Nat.clog 2 n + binaryProbeBound n + 3) := twoSum_cost_le target xs
    _ ≤ n * (7 * n.log2) := by
      apply Nat.mul_le_mul_left
      omega
    _ = 7 * (n * n.log2) := by ac_rfl

end TwoSum

end CLRS.GettingStarted
