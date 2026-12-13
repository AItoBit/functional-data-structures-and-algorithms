import Linear.CountOutput

/-! Indexed-storage charges for the chapter's counting routines. -/
namespace CLRS.Linear.Count
variable {α : Type*} {k : ℕ}

theorem writes_length (key : α → Fin k) (C : Vector ℕ k) (xs : List α) :
    (writes key C xs).length = xs.length := by
  induction xs generalizing C with
  | nil => simp [writes]
  | cons x xs ih => simp [writes,ih]

theorem positions_length (key : α → Fin k) (xs : List α) :
    (positions key xs).length = xs.length := by rw [positions,writes_length,List.length_reverse]

/-- Initializing the histogram, scanning the input, and scanning the
count vector each charge one per visited item. -/
def preprocessingWork (k n : ℕ) := k + n + k

/-- Two table reads and one subtraction. -/
def rangeQueryWork : ℕ := 3

theorem preprocessing_bounds (k n : ℕ) :
    k+n ≤ preprocessingWork k n ∧ preprocessingWork k n ≤ 2*(k+n) := by
  unfold preprocessingWork
  omega

/-- Each visited drive state takes a constant number of array comparisons,
indexed reads, increments and swaps in the indexed-storage model. -/
def driveVisits {n : ℕ} (P : Plan k n) (key : α → Fin k) : ℕ → ℕ → Vector ℕ k → (ℕ → α) → ℕ
  | 0,_,_,_ => 0
  | f+1,j,C,A =>
    if h : j < k then
      if C[j] < P.stop ⟨j,h⟩ then
        let z := cycle key C A ⟨j,h⟩
        1 + driveVisits P key f j z.1 z.2
      else 1 + driveVisits P key f (j+1) C A
    else 0

theorem drive_visits_bound {n : ℕ} (P : Plan k n) (key : α → Fin k) (f j : ℕ)
    (C : Vector ℕ k) (A : ℕ → α) :
    driveVisits P key f j C A ≤ f := by
  induction f generalizing j C A with
  | zero => rfl
  | succ f ih =>
    rw [driveVisits]
    split
    · split
      · have := ih j (cycle key C A ⟨j,‹_›⟩).1 (cycle key C A ⟨j,‹_›⟩).2
        dsimp only; omega
      · have := ih (j+1) C A
        omega
    · exact Nat.zero_le _

/-- Precompute one end table and initialize one cursor vector. The
drive adds at most n+k visits, even when some blocks are empty. -/
theorem cycle_work (key : α → Fin k) (A : ℕ → α) (n : ℕ) :
    preprocessingWork k n + k +
      driveVisits (plan key A n) key (n+k) 0 (Vector.ofFn (plan key A n).start) A ≤ 4*k+2*n := by
  have H := drive_visits_bound (plan key A n) key (n+k) 0
    (Vector.ofFn (plan key A n).start) A
  unfold preprocessingWork
  omega


def descendingBits (a : ℕ) (i : ℕ) : Bool := decide (i < a)

private theorem descending_zeros (a n : ℕ) :
    (zeros id (entries (descendingBits a) n)).length = n-a := by
  induction n with
  | zero => simp [entries,zeros]
  | succ n ih =>
    rw [entries_succ]
    unfold zeros at *
    rw [List.filter_append,List.length_append,ih]
    by_cases h : n < a
    · simp [descendingBits,h]; omega
    · simp [descendingBits,h]; omega

private theorem swaps_before_boundary (a n : ℕ) (hn : n ≤ a) :
    stableSwaps id (descendingBits a) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H := (stable_loop_spec id (descendingBits a) n).2.2 n le_rfl
    simp [stableSwaps,H,descendingBits,show n < a by omega,ih (by omega)]

/-- A block of ones followed by a block of zeros forces one adjacent
exchange per opposite-key pair. This implementation need not be linear. -/
theorem stable_quadratic_witness (a b : ℕ) :
    stableSwaps id (descendingBits a) (a+b) = a*b := by
  induction b with
  | zero => simpa using swaps_before_boundary a a le_rfl
  | succ b ih =>
    have H := stable_loop_spec id (descendingBits a) (a+b)
    have count := H.1
    rw [descending_zeros] at count
    have lookup := H.2.2 (a+b) le_rfl
    rw [Nat.add_succ,stableSwaps,lookup]
    simp [descendingBits,show ¬ a+b < a by omega,count,ih,Nat.mul_succ]

end CLRS.Linear.Count
