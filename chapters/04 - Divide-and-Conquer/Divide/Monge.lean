import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Problem 4-6. Monge arrays

Rows and columns are numbered from zero. The book's even rows therefore
have indices 1, 3, 5, … . The algorithm tabulates each recursive result
in an array so that a neighboring minimum can be read in constant time.
-/

namespace CLRS.Divide.Monge

abbrev Grid (α : Type*) := ℕ → ℕ → α

section
variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

def IsMonge (A : Grid α) (m n : ℕ) : Prop :=
  ∀ i k j l, i < k → k < m → j < l → l < n →
    A i j + A k l ≤ A i l + A k j

def Adjacent (A : Grid α) (m n : ℕ) : Prop :=
  ∀ i j, i + 1 < m → j + 1 < n →
    A i j + A (i+1) (j+1) ≤ A i (j+1) + A (i+1) j

variable {A : Grid α} {m n : ℕ}

private theorem stretch_columns (h : Adjacent A m n) {i j l : ℕ} (hi : i+1 < m)
    (hj : j < l) (hl : l < n) :
    A i j + A (i+1) l ≤ A i l + A (i+1) j := by
  induction l, hj using Nat.le_induction with
  | base => exact h i j hi hl
  | succ k hk ih =>
    apply le_of_add_le_add_right (a := A i k + A (i+1) k)
    calc
      _ = (A i j + A (i+1) k) + (A i k + A (i+1) (k+1)) := by ac_rfl
      _ ≤ _ := add_le_add (ih (by omega)) (h i k hi hl)
      _ = _ := by ac_rfl

/-- Part (a). First sum along two adjacent rows, then along all rows. -/
theorem adjacent_iff : IsMonge A m n ↔ Adjacent A m n := by
  refine ⟨fun h i j hi hj => h i _ j _ (by omega) hi (by omega) hj, ?_⟩
  intro h i k j l hik hk hjl hl
  induction k, hik using Nat.le_induction with
  | base => exact stretch_columns h hk hjl hl
  | succ p hp ih =>
    apply le_of_add_le_add_right (a := A p j + A p l)
    calc
      _ = (A i j + A p l) + (A p j + A (p+1) l) := by ac_rfl
      _ ≤ _ := add_le_add (ih (by omega)) (stretch_columns h hk hjl hl)
      _ = _ := by ac_rfl

omit [IsOrderedAddMonoid α] in
/-- Restricting to the book's even rows preserves the Monge property. -/
theorem even_rows (h : IsMonge A m n) :
    IsMonge (fun i => A (2*i+1)) (m/2) n := by
  intro i k j l hik hk hjl hl
  exact h _ _ j l (by omega) (by omega) hjl hl

omit [IsOrderedAddMonoid α] [AddCommGroup α] in
section
/-- The order on columns uses the left index to break ties. -/
def Best (row : ℕ → α) (lo hi j : ℕ) : Prop :=
  lo ≤ j ∧ j ≤ hi ∧
  ∀ k, lo ≤ k → k ≤ hi → row j ≤ row k ∧ (row j = row k → j ≤ k)

def Leftmost (row : ℕ → α) (n j : ℕ) : Prop :=
  0 < n ∧ Best row 0 (n-1) j

theorem Best.unique {row : ℕ → α} {lo hi j k : ℕ}
    (hj : Best row lo hi j) (hk : Best row lo hi k) : j = k := by
  obtain ⟨h₁,e₁⟩ := hj.2.2 k hk.1 hk.2.1
  obtain ⟨h₂,e₂⟩ := hk.2.2 j hj.1 hj.2.1
  exact le_antisymm (e₁ (le_antisymm h₁ h₂)) (e₂ (le_antisymm h₂ h₁))

theorem Best.restrict {row : ℕ → α} {lo hi a b j : ℕ}
    (h : Best row a b j) (ha : a ≤ lo) (hb : hi ≤ b) (hl : lo ≤ j) (hr : j ≤ hi) :
    Best row lo hi j :=
  ⟨hl, hr, fun k hk hk' => h.2.2 k (ha.trans hk) (hk'.trans hb)⟩

end
/-- Part (c). A strict decrease in the chosen column violates the four-point
inequality, since equal values in the first row favor the smaller index. -/
theorem monotone_minima (h : IsMonge A m n) {i k j l : ℕ} (hik : i < k) (hk : k < m)
    (hj : Leftmost (A i) n j) (hl : Leftmost (A k) n l) : j ≤ l := by
  by_contra! hlt
  have hn := hj.1
  have hnj := hj.2.2.1
  have hm := h i k l j hik hk hlt (by omega)
  obtain ⟨hu, he⟩ := hj.2.2.2 l hl.2.1 hl.2.2.1
  have hd := (hl.2.2.2 j hj.2.1 hj.2.2.1).1
  have hstrict : A i j < A i l := lt_of_le_of_ne hu (fun e => not_le_of_gt hlt (he e))
  exact (not_lt_of_ge hm) (add_lt_add_of_lt_of_le hstrict hd)

omit [IsOrderedAddMonoid α] [AddCommGroup α] in
section
/-- Inspect an inclusive interval from lo through lo+width. -/
def scan (row : ℕ → α) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | w+1 =>
    let j := scan row lo w
    if row (lo+w+1) < row j then lo+w+1 else j

theorem scan_best (row : ℕ → α) (lo w : ℕ) :
    Best row lo (lo+w) (scan row lo w) := by
  induction w with
  | zero =>
    simp only [scan, Nat.add_zero]
    exact ⟨le_rfl, le_rfl, fun k hk hk' => by rw [le_antisymm hk' hk]; simp⟩
  | succ w ih =>
    rw [scan]
    split
    · rename_i h
      refine ⟨by omega, by omega, ?_⟩
      intro k hk hk'
      by_cases last : k = lo+w+1
      · rw [last]; simp
      · have z := h.trans_le (ih.2.2 k hk (by omega)).1
        exact ⟨z.le, fun eq => (z.ne eq).elim⟩
    · rename_i h
      refine ⟨ih.1, by have := ih.2.1; omega, ?_⟩
      intro k hk hk'
      by_cases last : k = lo+w+1
      · rw [last]
        exact ⟨le_of_not_gt h, fun _ => by have := ih.2.1; omega⟩
      · exact ih.2.2 k hk (by omega)

theorem scan_full (row : ℕ → α) (hn : 0 < n) : Leftmost row n (scan row 0 (n-1)) :=
  ⟨hn, by simpa only [zero_add] using scan_best row 0 (n-1)⟩

/-- Once a global minimizer is known to lie inside the interval, scanning
only that interval returns the same leftmost index. -/
theorem scan_between {row : ℕ → α} {lo hi j : ℕ}
    (h : Leftmost row n j) (hl : lo ≤ j) (hr : j ≤ hi) (hb : hi < n) :
    Leftmost row n (scan row lo (hi-lo)) := by
  have hs := scan_best row lo (hi-lo)
  rw [Nat.add_sub_of_le (hl.trans hr)] at hs
  rw [hs.unique (h.2.restrict (Nat.zero_le _) (by omega) hl hr)]
  exact h

end
end

section Examples

/-- Arrays of integers, embedded entrywise into the reals. -/
def realGrid (A : Grid ℤ) : Grid ℝ := fun i j => A i j

private theorem finite_check {A : Grid ℤ} {m n : ℕ}
    (h : ∀ i : Fin m, ∀ j : Fin n,
      A i j + A (i+1) (j+1) ≤ A i (j+1) + A (i+1) j) :
    IsMonge (realGrid A) (m+1) (n+1) := by
  apply adjacent_iff.mpr
  intro i j hi hj
  unfold realGrid
  have he := h ⟨i, by omega⟩ ⟨j, by omega⟩
  exact_mod_cast he

def exampleGrid : Grid ℤ := fun i j =>
  ([[10,17,13,28,23], [17,22,16,29,23], [24,28,22,34,24], [11,13,6,17,7],
    [45,44,32,37,23], [36,33,19,21,6], [75,66,51,53,34]] : List (List ℤ)).getD i [] |>.getD j 0

theorem example_monge : IsMonge (realGrid exampleGrid) 7 5 :=
  finite_check (m := 6) (n := 4) (by decide)

def exerciseGrid : Grid ℤ := fun i j =>
  ([[37,23,22,32], [21,6,7,10], [53,34,30,31], [32,13,9,6],
    [43,21,15,8]] : List (List ℤ)).getD i [] |>.getD j 0

/-- Part (b). The middle adjacent pair in the first two rows fails. -/
theorem exercise_not_monge : ¬ IsMonge (realGrid exerciseGrid) 5 4 := by
  intro h
  have he := h 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
  change ((23 : ℤ) : ℝ) + ((7 : ℤ) : ℝ) ≤ ((22 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) at he
  norm_num at he

/-- Change only the first row's third entry, from 22 to 24. -/
def repaired : Grid ℤ := fun i j => if i = 0 ∧ j = 2 then 24 else exerciseGrid i j

theorem repaired_monge : IsMonge (realGrid repaired) 5 4 :=
  finite_check (m := 4) (n := 3) (by decide)

end Examples

/-! ## Parts (d) and (e). Tabulated divide-and-conquer search -/

def index (B : Array ℕ) (i : ℕ) : ℕ := B[i]?.getD 0

def Solved {α : Type*} [LinearOrder α] (A : Grid α) (m n : ℕ) (B : Array ℕ) : Prop :=
  B.size = m ∧ ∀ i, i < m → Leftmost (A i) n (index B i)

def evens {α : Type*} (A : Grid α) : Grid α := fun i => A (2*i+1)

/-- For odd row 2p in zero-based indexing, search inclusively between
edge p and edge (p+1). The sentinels are the first and last column. -/
def edge (B : Array ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => if p < B.size then index B p else n-1

/-- Count candidate positions in the first q intervals. -/
def reads (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => reads b q + (b (q+1) - b q + 1)

theorem telescope (b : ℕ → ℕ) (hz : b 0 = 0) (q : ℕ)
    (h : ∀ i < q, b i ≤ b (i+1)) : reads b q = b q + q := by
  induction q with
  | zero => simp [reads, hz]
  | succ q ih =>
    rw [reads, ih (fun i hi => h i (by omega))]
    have := h q (by omega)
    omega

section
variable {α : Type*} [LinearOrder α]

/-- On the recursive rows read the cached answer. On the other rows
perform one inclusive scan in the certified interval. -/
def fillRow (A : Grid α) (n : ℕ) (B : Array ℕ) (i : ℕ) : ℕ :=
  let p := i / 2
  if i % 2 = 1 then index B p
  else scan (A i) (edge B n p) (edge B n (p+1) - edge B n p)

def fill (A : Grid α) (m n : ℕ) (B : Array ℕ) : Array ℕ :=
  Array.ofFn (fun i : Fin m => fillRow A n B i.val)

theorem fill_index (A : Grid α) {m n i : ℕ} (B : Array ℕ) (hi : i < m) :
    index (fill A m n B) i = fillRow A n B i := by
  rw [index, fill, Array.getElem?_ofFn, dif_pos hi]
  rfl

/-- Work counts output slots written and candidate positions inspected.
Each position needs at most one comparison, and each row constant overhead.
The two arrays in the recursion are views of the original rows. -/
structure Result where
  cols : Array ℕ
  work : ℕ

def solve (A : Grid α) (m n : ℕ) : Result :=
  if m = 0 then ⟨#[],0⟩
  else
    let sub := solve (evens A) (m/2) n
    ⟨fill A m n sub.cols,
      sub.work + m + reads (edge sub.cols n) ((m+1)/2)⟩
termination_by m
decreasing_by omega

variable [AddCommGroup α] [IsOrderedAddMonoid α]
variable {A : Grid α} {m n : ℕ} {B : Array ℕ}

theorem odd_interval (h : IsMonge A m n) (hs : Solved (evens A) (m/2) n B)
    {p j : ℕ} (hp : 2*p < m) (hj : Leftmost (A (2*p)) n j) :
    edge B n p ≤ j ∧ j ≤ edge B n (p+1) ∧ edge B n (p+1) < n := by
  have hn := hj.1
  have hsize := hs.1
  constructor
  · cases p with
    | zero => simp [edge]
    | succ p =>
      rw [edge, if_pos (by omega)]
      exact monotone_minima h (i := 2*p+1) (by omega) hp (hs.2 p (by omega)) hj
  · rw [edge]
    split
    · have hnext := hs.2 p (by omega)
      have := hnext.2.2.1
      exact ⟨monotone_minima h (k := 2*p+1) (by omega) (by omega) hj hnext, by omega⟩
    · exact ⟨hj.2.2.1, by omega⟩

theorem fill_correct (h : IsMonge A m n) (hn : 0 < n)
    (hs : Solved (evens A) (m/2) n B) : Solved A m n (fill A m n B) := by
  refine ⟨by simp [fill], ?_⟩
  intro i hi
  rw [fill_index A B hi, fillRow]
  split
  · have he := hs.2 (i/2) (by omega)
    unfold evens at he
    rwa [show 2 * (i / 2) + 1 = i by omega] at he
  · have he : 2 * (i / 2) = i := by omega
    have hj := scan_full (A (2 * (i/2))) hn
    obtain ⟨hl,hr,hb⟩ := odd_interval h hs (p := i/2) (by omega) hj
    have ht := scan_between hj hl hr hb
    rwa [he] at ht

/-- One round costs at most m+n−1 candidate inspections. The right edge
of each scan is the next scan's left edge. -/
theorem fill_reads (h : IsMonge A m n) (hn : 0 < n)
    (hs : Solved (evens A) (m/2) n B) :
    reads (edge B n) ((m+1)/2) ≤ m + n - 1 := by
  have hu (p : ℕ) (hp : p < (m+1)/2) :
      edge B n p ≤ edge B n (p+1) ∧ edge B n (p+1) < n := by
    obtain ⟨hl, hr, hb⟩ :=
      odd_interval h hs (p := p) (by omega) (scan_full (A (2*p)) hn)
    exact ⟨hl.trans hr, hb⟩
  rw [telescope _ (by simp [edge]) _ (fun i hi => (hu i hi).1)]
  have he : edge B n ((m+1)/2) < n := by
    generalize hq : (m+1)/2 = q
    cases q with
    | zero => exact hn
    | succ q => exact (hu q (by omega)).2
  omega

/-- The returned array contains the leftmost minimizer in every row. -/
theorem solve_correct (h : IsMonge A m n) (hn : 0 < n) :
    Solved A m n (solve A m n).cols := by
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rw [solve]
    split
    · subst m; simp [Solved]
    · exact fill_correct h hn (ih (m/2) (by omega) (even_rows h))

/-- The recursion uses one subproblem of half the height, plus a linear
pass for the odd rows. -/
theorem work_recurrence (h : IsMonge A m n) (hn : 0 < n) (hm : 0 < m) :
    (solve A m n).work ≤ (solve (evens A) (m/2) n).work + 2*m + n := by
  have hs : Solved (evens A) (m/2) n (solve (evens A) (m/2) n).cols :=
    solve_correct (even_rows h) hn
  have hr := fill_reads h hn hs
  rw [solve, if_neg hm.ne']
  dsimp only
  omega

theorem work_bound (h : IsMonge A m n) (hn : 0 < n) :
    (solve A m n).work ≤ 4*m + n * (Nat.log 2 m + 1) := by
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases small : m < 2
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · rw [solve, if_pos rfl]; simp
      · have ht := work_recurrence h hn (by decide)
        rw [show 1/2 = (0:ℕ) from rfl, solve.eq_1 (evens A) 0 n, if_pos rfl] at ht
        dsimp only at ht
        simp only [Nat.log_of_lt small, zero_add, mul_one]
        omega
    · have sub := ih (m/2) (A := evens A) (by omega) (even_rows h)
      have ht := work_recurrence h hn (by omega)
      rw [Nat.log_of_one_lt_of_le (by decide) (by omega), Nat.mul_add, mul_one]
      omega

/-- Uniform O(m + n log m), with the logarithm rounded down, for m ≥ 2. -/
theorem work_bigO (h : IsMonge A m n) (hn : 0 < n) (hm : 2 ≤ m) :
    (solve A m n).work ≤ 4 * (m + n * Nat.log 2 m) := by
  have ht := work_bound h hn
  have hlog := Nat.log_pos (by decide : 1 < 2) hm
  have he := Nat.le_mul_of_pos_right n hlog
  rw [Nat.mul_add, mul_one] at ht
  omega

end
end CLRS.Divide.Monge
