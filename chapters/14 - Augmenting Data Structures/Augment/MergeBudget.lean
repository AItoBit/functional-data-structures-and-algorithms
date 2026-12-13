import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

namespace CLRS.Augment.MergeBudget

open List.MergeSort.Internal

/-- Stable merge paired with the number of comparator calls actually made. -/
def merge (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let out := merge le xs (y :: ys)
      (x :: out.1, out.2 + 1)
    else
      let out := merge le (x :: xs) ys
      (y :: out.1, out.2 + 1)

theorem merge_spec (le : α → α → Bool) (xs ys : List α) :
    (merge le xs ys).1 = xs.merge ys le ∧ (merge le xs ys).2 ≤ xs.length + ys.length := by
  fun_induction merge le xs ys <;> simp only [merge, List.nil_merge, List.merge_right,
    List.cons_merge_cons, List.length_cons] at *
  · exact ⟨trivial, Nat.zero_le _⟩
  · exact ⟨trivial, Nat.zero_le _⟩
  · rename_i h ih
    simp [h, ih.1]
    omega
  · rename_i h ih
    simp [h, ih.1]
    omega

/-- The depth budget only makes the recursion structural. The public
entry point chooses sufficient fuel from the list length, so it never
truncates the mathematical merge sort. -/
def withFuel (le : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [x] => ([x],0)
  | d+1, x :: y :: xs =>
    let lr := splitInTwo ⟨x :: y :: xs, rfl⟩
    let a := withFuel le d lr.1.1
    let b := withFuel le d lr.2.1
    let out := merge le a.1 b.1
    (out.1, a.2 + b.2 + out.2)

theorem withFuel_spec (le : α → α → Bool) (d : ℕ) (xs : List α) (h : xs.length ≤ 2^d) :
    (withFuel le d xs).1 = xs.mergeSort le ∧
      (withFuel le d xs).2 ≤ xs.length * d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [withFuel]
    | cons x ys =>
      cases ys with
      | nil => simp [withFuel]
      | cons y ys => simp at h
  | succ d ih =>
    cases xs with
    | nil => simp [withFuel]
    | cons x ys =>
      cases ys with
      | nil => simp [withFuel]
      | cons y ys =>
        let xs := x :: y :: ys
        let lr := splitInTwo (n:=xs.length) ⟨xs, rfl⟩
        have left : lr.1.1.length = (xs.length+1)/2 := lr.1.2
        have right : lr.2.1.length = xs.length/2 := lr.2.2
        have total : lr.1.1.length + lr.2.1.length = xs.length := by omega
        have hs : xs.length ≤ 2^d * 2 := by simpa only [Nat.pow_succ] using h
        have ha : lr.1.1.length ≤ 2^d := by omega
        have hb : lr.2.1.length ≤ 2^d := by omega
        obtain ⟨ae, ac⟩ := ih lr.1.1 ha
        obtain ⟨be, bc⟩ := ih lr.2.1 hb
        let a := withFuel le d lr.1.1
        let b := withFuel le d lr.2.1
        have me := merge_spec le a.1 b.1
        have mc : (merge le a.1 b.1).2 ≤ xs.length := by
          simpa only [a, b, ae, be, List.length_mergeSort, total] using me.2
        constructor
        · rw [withFuel, List.mergeSort]
          change (merge le a.1 b.1).1 = (lr.1.1.mergeSort le).merge (lr.2.1.mergeSort le) le
          rw [me.1]
          change ((withFuel le d lr.1.1).1).merge (withFuel le d lr.2.1).1 le = _
          rw [ae, be]
        · change a.2 + b.2 + (merge le a.1 b.1).2 ≤ xs.length * (d+1)
          have sub : lr.1.1.length*d + lr.2.1.length*d = xs.length*d := by
            rw [← Nat.add_mul, total]
          rw [Nat.mul_succ]
          change a.2 ≤ _ at ac
          change b.2 ≤ _ at bc
          omega

def sort (le : α → α → Bool) (xs : List α) : List α × ℕ :=
  withFuel le (Nat.clog 2 xs.length) xs

theorem sort_spec (le : α → α → Bool) (xs : List α) :
    (sort le xs).1 = xs.mergeSort le ∧
      (sort le xs).2 ≤ xs.length * Nat.clog 2 xs.length :=
  withFuel_spec le _ xs (Nat.le_pow_clog (by decide) _)

theorem sort_perm (le : α → α → Bool) (xs : List α) : (sort le xs).1.Perm xs := by
  rw [(sort_spec le xs).1]
  exact List.mergeSort_perm xs le

theorem sort_order (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (xs : List α) :
    (sort le xs).1.Pairwise (fun a b => le a b) := by
  rw [(sort_spec le xs).1]
  exact List.sorted_mergeSort trans total xs

end CLRS.Augment.MergeBudget
