import Elementary.ListHeap
import Mathlib.Data.Nat.Log

/-! # Union of unsorted linked lists with overlapping key sets

Each half of a list can be obtained by a linear split pass. The charge includes
the split pass and two-finger merge. The logarithmic depth is computed from
the length of each input list.
-/
namespace CLRS.Elementary.ListHeap

variable {α : Type*} [LinearOrder α]

/-- At every internal node, compare by merge and charge two linear passes
for computing lengths and splitting. -/
def sortPasses : ℕ → List α → List α × ℕ
  | 0, xs => (xs, 0)
  | d + 1, xs =>
    let k := xs.length / 2
    let l := sortPasses d (xs.take k)
    let r := sortPasses d (xs.drop k)
    let m := merge l.1 r.1
    (m.1, l.2 + r.2 + m.2 + 2 * xs.length)

theorem sortPasses_spec (d : ℕ) (xs : List α) (h : xs.length ≤ 2 ^ d) (hn : xs.Nodup) :
    (sortPasses d xs).1.Pairwise (· < ·) ∧
    (∀ x, x ∈ (sortPasses d xs).1 ↔ x ∈ xs) ∧
    (sortPasses d xs).1.length ≤ xs.length ∧
    (sortPasses d xs).2 ≤ 4 * (xs.length * d) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortPasses]
    | cons x xs =>
      cases xs with
      | nil => simp [sortPasses]
      | cons y ys => simp at h
  | succ d ih =>
    let k := xs.length / 2
    let l := xs.take k
    let r := xs.drop k
    have hl : l.length ≤ 2 ^ d := by
      rw [Nat.pow_succ] at h
      simp only [l, k, List.length_take]
      omega
    have hr : r.length ≤ 2 ^ d := by
      rw [Nat.pow_succ] at h
      simp only [r, k, List.length_drop]
      omega
    have hsplit : l ++ r = xs := List.take_append_drop k xs
    have hlen : l.length + r.length = xs.length := by
      rw [← List.length_append, hsplit]
    obtain ⟨hlS, hlMem, hlLen, hlCost⟩ := ih l hl (hn.sublist (List.take_sublist k xs))
    obtain ⟨hrS, hrMem, hrLen, hrCost⟩ := ih r hr (hn.sublist (List.drop_sublist k xs))
    let a := sortPasses d l
    let b := sortPasses d r
    change (merge a.1 b.1).1.Pairwise (· < ·) ∧
      (∀ x, x ∈ (merge a.1 b.1).1 ↔ x ∈ xs) ∧
      (merge a.1 b.1).1.length ≤ xs.length ∧
      a.2 + b.2 + (merge a.1 b.1).2 + 2 * xs.length ≤ 4 * (xs.length * (d + 1))
    refine ⟨merge_sorted _ _ hlS hrS, fun x => ?_, ?_, ?_⟩
    · rw [merge_mem, hlMem, hrMem, ← List.mem_append, hsplit]
    · have hm := merge_length a.1 b.1
      change a.1.length ≤ l.length at hlLen
      change b.1.length ≤ r.length at hrLen
      omega
    · have hm := merge_work a.1 b.1
      change a.1.length ≤ l.length at hlLen
      change b.1.length ≤ r.length at hrLen
      change a.2 ≤ 4 * (l.length * d) at hlCost
      change b.2 ≤ 4 * (r.length * d) at hrCost
      have hh := congrArg (· * d) hlen
      simp only [Nat.add_mul] at hh
      rw [Nat.mul_succ xs.length d]
      omega

def sortUnsorted (xs : List α) := sortPasses (Nat.clog 2 xs.length) xs

def unionUnsorted (xs ys : List α) : List α × ℕ :=
  let l := sortUnsorted xs
  let r := sortUnsorted ys
  let m := merge l.1 r.1
  (m.1, l.2 + r.2 + m.2)

theorem unionUnsorted_correct (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup) :
    (unionUnsorted xs ys).1.Nodup ∧ (∀ z, z ∈ (unionUnsorted xs ys).1 ↔ z ∈ xs ∨ z ∈ ys) ∧
    (unionUnsorted xs ys).2 ≤ 4 * (xs.length * Nat.clog 2 xs.length + ys.length * Nat.clog 2 ys.length) +
      2 * (xs.length + ys.length) := by
  obtain ⟨hlS, hlMem, hlLen, hlCost⟩ :=
    sortPasses_spec _ xs (Nat.le_pow_clog (by decide) _) hx
  obtain ⟨hrS, hrMem, hrLen, hrCost⟩ :=
    sortPasses_spec _ ys (Nat.le_pow_clog (by decide) _) hy
  let l := sortUnsorted xs
  let r := sortUnsorted ys
  change (merge l.1 r.1).1.Nodup ∧ (∀ z, z ∈ (merge l.1 r.1).1 ↔ z ∈ xs ∨ z ∈ ys) ∧
    l.2 + r.2 + (merge l.1 r.1).2 ≤ _
  refine ⟨(merge_sorted _ _ hlS hrS).imp ne_of_lt, fun z => ?_, ?_⟩
  · rw [merge_mem, show z ∈ l.1 ↔ z ∈ xs from hlMem z, show z ∈ r.1 ↔ z ∈ ys from hrMem z]
  · have hm := merge_work l.1 r.1
    change l.1.length ≤ xs.length at hlLen
    change r.1.length ≤ ys.length at hrLen
    change l.2 ≤ _ at hlCost
    change r.2 ≤ _ at hrCost
    rw [Nat.mul_add]
    omega

end CLRS.Elementary.ListHeap
