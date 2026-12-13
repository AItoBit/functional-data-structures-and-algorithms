import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-! # Problem 4-5. Testing chips

A report table contains the answer in each direction. One jig test reads
both entries. The surviving representatives are a sublist of the original
chips, so distinct inputs require no self-tests. -/

namespace CLRS.Divide.Chips

variable {α : Type*}

/-- Good chips give truthful reports. The other entries are unrestricted. -/
def Truthful (good : α → Bool) (report : α → α → Bool) : Prop :=
  ∀ x, good x = true → ∀ y, report x y = good y

def Majority (good : α → Bool) (xs : List α) : Prop :=
  xs.length < 2 * xs.countP good

def agree (r : α → α → Bool) (x y : α) : Bool := r x y && r y x

/-- All four outcomes. Two endorsements imply equal quality, and any
negative response excludes the possibility of two good chips. -/
theorem outcome {g : α → Bool} {r : α → α → Bool} (hr : Truthful g r) (x y : α) :
    (agree r x y = true → g x = g y) ∧
    (agree r x y = false → g x = false ∨ g y = false) := by
  have hx := hr x
  have hy := hr y
  cases h : g x <;> cases k : g y <;> simp [agree, h, k] at hx hy ⊢
  · simp [hy x, h]
  · simp [hx y, k]
  · simp [hx y, hy x, h, k]

/-- Part (a). Even access to the whole report table cannot distinguish
two possible worlds with only one good chip. Hence adaptive pair queries
cannot identify the good set in general. Both worlds have the same count. -/
theorem impossible (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ decode : (ℕ → ℕ → Bool) → ℕ → Bool,
      ∀ (g : ℕ → Bool) (r : ℕ → ℕ → Bool), Truthful g r →
        2 * (List.range n).countP g ≤ n → ∀ x < n, decode r x = g x := by
  rintro ⟨decode, hd⟩
  let r (x y : ℕ) := y == x
  have same (i : ℕ) (hi : i < n) :
      decode r 0 = (0 == i) := by
    refine hd (fun t => t == i) r ?_ ?_ 0 (by omega)
    · intro x hx y
      simp only [beq_iff_eq] at hx
      rw [hx]
    · rw [← List.count_eq_countP, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hi)]
      omega
  have h := (same 0 (by omega)).symm.trans (same 1 (by omega))
  contradiction

/-- Disjoint pairs. When both chips endorse each other, keep the first. -/
def pairs (r : α → α → Bool) : List α → List α
  | [] | [_] => []
  | x :: y :: xs =>
    if agree r x y then x :: pairs r xs else pairs r xs

def pairTests : List α → ℕ
  | [] | [_] => 0
  | _ :: _ :: xs => pairTests xs + 1

theorem pair_count (xs : List α) : pairTests xs = xs.length / 2 := by
  induction xs using pairTests.induct <;> simp [pairTests, *]
  omega

theorem pair_size (r : α → α → Bool) (xs : List α) :
    (pairs r xs).length ≤ xs.length / 2 ∧ (pairs r xs).Sublist xs := by
  induction xs using pairTests.induct with
  | case1 => simp [pairs]
  | case2 x => simp [pairs]
  | case3 x y xs ih =>
    rw [pairs]
    split
    · exact ⟨by simp; omega, (ih.2.cons y).cons₂ x⟩
    · exact ⟨by simp; omega, (ih.2.cons y).cons x⟩

/-- Signed excess counts good chips minus bad chips. -/
def excess (g : α → Bool) (xs : List α) : ℤ := 2 * (xs.countP g : ℤ) - xs.length

theorem excess_cons (g : α → Bool) (x : α) (xs : List α) :
    excess g (x :: xs) = excess g xs + if g x then 1 else -1 := by
  simp only [excess, List.countP_cons, List.length_cons]
  split <;> omega

theorem excess_pos {g : α → Bool} {xs : List α} :
    Majority g xs ↔ 0 < excess g xs := by
  unfold Majority excess
  omega

/-- A discarded pair contributes at most zero. A retained pair contributes
twice the excess of its representative. -/
theorem pair_excess {g : α → Bool} {r : α → α → Bool} (hr : Truthful g r)
    (xs : List α) (he : xs.length % 2 = 0) : excess g xs ≤ 2 * excess g (pairs r xs) := by
  induction xs using pairTests.induct with
  | case1 => simp [pairs, excess]
  | case2 x => simp at he
  | case3 x y xs ih =>
    simp only [List.length_cons] at he
    have h := ih (by omega)
    rw [pairs, excess_cons, excess_cons]
    by_cases hxy : agree r x y = true
    · rw [if_pos hxy, excess_cons, (outcome hr x y).1 hxy]
      omega
    · rw [if_neg hxy]
      have hb := (outcome hr x y).2 (Bool.eq_false_iff.mpr hxy)
      rcases hb with hx | hy
      · simp only [hx, Bool.false_eq_true, if_false]
        split <;> omega
      · simp only [hy, Bool.false_eq_true, if_false]
        split <;> omega

/-- For odd size, set aside the first chip. Include it precisely when the
number of representatives is even. This parity rule resolves a possible tie. -/
def reduce (r : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    if xs.length % 2 = 0 then
      let ys := pairs r xs
      if ys.length % 2 = 0 then x :: ys else ys
    else pairs r (x :: xs)

/-- Number of jig tests for the reduction, including the odd-size case. -/
def reduceTests : List α → ℕ
  | [] => 0
  | x :: xs => if xs.length % 2 = 0 then pairTests xs else pairTests (x :: xs)

theorem reduce_count (xs : List α) : reduceTests xs = xs.length / 2 := by
  cases xs with
  | nil => simp [reduceTests]
  | cons x xs =>
    simp only [reduceTests, pair_count, List.length_cons]
    split <;> omega

theorem reduce_size (r : α → α → Bool) (xs : List α) :
    (reduce r xs).length ≤ (xs.length + 1) / 2 ∧ (reduce r xs).Sublist xs := by
  cases xs with
  | nil => simp [reduce]
  | cons x xs =>
    have h := pair_size r xs
    have h' := pair_size r (x :: xs)
    simp only [List.length_cons] at h' ⊢
    rw [reduce]
    split
    · dsimp only
      split
      · exact ⟨by simp only [List.length_cons]; omega, h.2.cons₂ x⟩
      · exact ⟨by omega, h.2.cons x⟩
    · exact ⟨by omega, h'.2⟩

/-- Part (b). A strict majority survives one round for both parities. -/
theorem reduce_majority {g : α → Bool} {r : α → α → Bool} (hr : Truthful g r)
    {xs : List α} (hm : Majority g xs) : Majority g (reduce r xs) := by
  rw [excess_pos] at hm ⊢
  cases xs with
  | nil => exact hm
  | cons x xs =>
    rw [reduce]
    split
    · rename_i he
      have h := pair_excess hr xs he
      rw [excess_cons] at hm
      dsimp only
      split
      · rw [excess_cons]
        unfold excess at *
        split at hm <;> split <;> omega
      · unfold excess at *
        split at hm <;> omega
    · have h := pair_excess hr (x :: xs) (by simp only [List.length_cons]; omega)
      omega

/-- The selected chip and the number of pair tests used to find it. -/
def findGood (r : α → α → Bool) (xs : List α) : Option α × ℕ :=
  if 2 ≤ xs.length then
    let recResult := findGood r (reduce r xs)
    (recResult.1, reduceTests xs + recResult.2)
  else (xs.head?, 0)
termination_by xs.length
decreasing_by have := (reduce_size r xs).1; omega

/-- The recurrence has one recursive call on at most the rounded-up half. -/
theorem test_recurrence (r : α → α → Bool) (xs : List α) (h : 2 ≤ xs.length) :
    (findGood r xs).2 = xs.length / 2 + (findGood r (reduce r xs)).2 := by
  rw [findGood, if_pos h, reduce_count]

theorem findGood_spec {g : α → Bool} {r : α → α → Bool} (hr : Truthful g r)
    (xs : List α) (hm : Majority g xs) :
    ∃ chip ∈ xs, (findGood r xs).1 = some chip ∧ g chip = true ∧
      (findGood r xs).2 < xs.length := by
  induction xs using findGood.induct r with
  | case1 xs h ih =>
    obtain ⟨chip, hc, he, hg, ht⟩ := ih (reduce_majority hr hm)
    have hs := reduce_size r xs
    refine ⟨chip, hs.2.mem hc, ?_, hg, ?_⟩
    · rw [findGood, if_pos h]
      exact he
    · rw [test_recurrence r xs h]
      omega
  | case2 xs h =>
    rw [findGood, if_neg h]
    cases xs with
    | nil => simp [Majority] at hm
    | cons x xs =>
      have hx : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      subst xs
      cases hg : g x <;> simp [Majority, List.countP_cons, hg] at hm ⊢

/-- A verified chip labels itself without a test. Query it against each
other chip exactly once. The second pass may use fresh reports. -/
def classify [DecidableEq α] (r fresh : α → α → Bool) (xs : List α) :
    List (α × Bool) × ℕ :=
  match findGood r xs with
  | (none, t) => ([], t)
  | (some x, t) =>
    (xs.map (fun y => (y, if y = x then true else fresh x y)), t + (xs.filter (fun y => y != x)).length)

/-- Part (c). The labels are correct and the number of tests is between
n−1 and 2n−2, proving linear growth. -/
theorem classify_spec [DecidableEq α] {g : α → Bool} {r fresh : α → α → Bool}
    (hr : Truthful g r) (hf : Truthful g fresh) (xs : List α)
    (hd : xs.Nodup) (hm : Majority g xs) :
    (classify r fresh xs).1 = xs.map (fun y => (y, g y)) ∧
    xs.length - 1 ≤ (classify r fresh xs).2 ∧
    (classify r fresh xs).2 ≤ 2 * (xs.length - 1) := by
  obtain ⟨x, hx, he, hg, ht⟩ := findGood_spec hr xs hm
  have hrest := List.length_erase_of_mem hx
  have hlabels : (fun y => (y, if y = x then true else fresh x y)) = (fun y => (y, g y)) := by
    funext y
    split
    · subst y; rw [hg]
    · rw [hf x hg y]
  unfold classify
  generalize heq : findGood r xs = res at *
  rcases res with ⟨o,t⟩
  simp only at he ht
  subst o
  simp only [hlabels, ← hd.erase_eq_filter x, hrest, true_and]
  omega

end CLRS.Divide.Chips
