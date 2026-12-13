import Linear.Radix
import Linear.Count

namespace CLRS.Linear.Radix
variable {α : Type*} {b : ℕ}

def counted (hb : 0 < b) (key : α → ℕ) (d : ℕ) (xs : List α) :=
  run hb key Count.sort d xs

theorem counted_perm (hb : 0 < b) (key : α → ℕ) (d : ℕ) (xs : List α) :
    (counted hb key d xs).Perm xs :=
  run_perm hb key Count.sort Count.sort_perm xs d

theorem counted_sorted (hb : 0 < b) (key : α → ℕ) (d : ℕ) (xs : List α)
    (bounds : ∀ a ∈ xs, key a < b^d) :
    (counted hb key d xs).Pairwise (fun a c => key a ≤ key c) :=
  run_sorted hb key Count.sort Count.sort_perm Count.sort_sorted Count.filter_sort xs d bounds

theorem change_filter {key : α → ℕ} {f : α → Fin b} {xs : List α} {v : ℕ}
    (j : Fin b) (h : ∀ a, key a = v → f a = j) :
    (xs.filter fun a => decide (f a = j)).filter (fun a => decide (key a = v)) =
      xs.filter (fun a => decide (key a = v)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases q : key a = v
    · simp [q,h a q,ih]
    · by_cases s : f a = j <;> simp [q,s,ih]

theorem counted_stable (hb : 0 < b) (key : α → ℕ) (d : ℕ) (xs : List α) :
    StableOn key xs (counted hb key d xs) := by
  intro v
  induction d with
  | zero => rfl
  | succ d ih =>
    let f := fun a => digit b hb d (key a)
    let j := digit b hb d v
    have h (a : α) (e : key a = v) : f a = j := by simp [f,j,e]
    change (Count.sort f (counted hb key d xs)).filter _ = _
    rw [← change_filter j h, Count.filter_sort, change_filter j h, ih]

/-- Count a pass on the current list and recurse over all earlier passes. -/
def work (hb : 0 < b) (key : α → ℕ) (xs : List α) : ℕ → ℕ
  | 0 => 0
  | d+1 => work hb key xs d + Count.work b (counted hb key d xs).length

theorem counted_work (hb : 0 < b) (key : α → ℕ) (xs : List α) (d : ℕ) :
    work hb key xs d = 2*d*(xs.length+b) := by
  induction d with
  | zero => simp [work]
  | succ d ih =>
    rw [work, ih, (counted_perm hb key d xs).length_eq, Count.work_exact]
    ring

/-- Exercise 8.3-4. Use exactly three base-n digits. -/
theorem cubic_range {xs : List ℕ} (hn : 0 < xs.length)
    (bounds : ∀ x ∈ xs, x < xs.length^3) :
    (counted hn id 3 xs).Pairwise (· ≤ ·) ∧
      (counted hn id 3 xs).Perm xs ∧ work hn id xs 3 = 12*xs.length := by
  refine ⟨counted_sorted hn id 3 xs bounds, counted_perm hn id 3 xs,?_⟩
  rw [counted_work]
  ring

def bitPasses (width chunk : ℕ) := (width+chunk-1)/chunk

theorem bits_bounded {width chunk x : ℕ} (hc : 0 < chunk) (h : x < 2^width) :
    x < (2^chunk)^(bitPasses width chunk) := by
  have t := Nat.mod_add_div (width+chunk-1) chunk
  have u := Nat.mod_lt (width+chunk-1) hc
  rw [← Nat.pow_mul]
  exact h.trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold bitPasses; omega))

theorem bit_radix {xs : List ℕ} {width chunk : ℕ} (hc : 0 < chunk)
    (h : ∀ x ∈ xs, x < 2^width) :
    (counted (Nat.two_pow_pos chunk) id (bitPasses width chunk) xs).Pairwise (· ≤ ·) ∧
    work (Nat.two_pow_pos chunk) id xs (bitPasses width chunk) =
      2 * bitPasses width chunk * (xs.length + 2^chunk) :=
  ⟨counted_sorted _ _ _ _ (fun x hx => bits_bounded hc (h x hx)), counted_work _ _ _ _⟩

end CLRS.Linear.Radix
