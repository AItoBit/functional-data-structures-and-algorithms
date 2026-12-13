import Augment.MergeBudget
import Augment.CountChordBackend
import Augment.RectangleIndex

/-! The two sweep bounds include the initial stable event ordering as well
as all operations on the verified augmented search-tree backends. -/

namespace CLRS.Augment.CountPairs

variable {α : Type*} [LinearOrder α]

def countChordsWithSort (xs : List (Chord α)) : ℕ × ℕ :=
  let order := MergeBudget.sort (fun a b : Chord α => decide (b.lo ≤ a.lo)) xs
  let out := (chordWalk (backend α) order.1).2
  (out.1, order.2 + out.2)

theorem countChordsWithSort_spec (xs : List (Chord α)) (distinct : (endpoints xs).Nodup)
    (proper : ∀ x ∈ xs, x.lo < x.hi) :
    (countChordsWithSort xs).1 = chordPairs xs ∧
      (countChordsWithSort xs).2 ≤
        xs.length * (Nat.clog 2 xs.length + (6 * Nat.log 2 (xs.length+1) + 6)) := by
  let le := fun a b : Chord α => decide (b.lo ≤ a.lo)
  have he : (MergeBudget.sort le xs).1 = sortedChords xs := (MergeBudget.sort_spec le xs).1
  have work := (MergeBudget.sort_spec le xs).2
  have sweep := countChords_spec xs distinct proper
  change ((chordWalk (backend α) (MergeBudget.sort le xs).1).2).1 = _ ∧
    (MergeBudget.sort le xs).2 + ((chordWalk (backend α) (MergeBudget.sort le xs).1).2).2 ≤ _
  rw [he, Nat.mul_add]
  exact ⟨sweep.1, Nat.add_le_add work sweep.2⟩

end CLRS.Augment.CountPairs

namespace CLRS.Augment.RectangleSweep

variable {α : Type*} [LinearOrder α] {n : ℕ}

def detectWithSort (rs : Fin n → Rectangle α) : Bool × ℕ :=
  let order := MergeBudget.sort (fun a b => decide (EventLE rs a b)) (rawEvents n)
  let ops := backend rs
  let out := sweep ops ops.empty order.1
  (out.1, order.2 + out.2)

theorem detectWithSort_spec (rs : Fin n → Rectangle α) (proper : ∀ i, (rs i).Proper) :
    ((detectWithSort rs).1 = true ↔ ∃ i j, i ≠ j ∧ Overlap (rs i) (rs j)) ∧
    (detectWithSort rs).2 ≤
      2*n * (Nat.clog 2 (2*n) + (4 * Nat.log 2 (n+1) + 4)) := by
  let le := fun a b => decide (EventLE rs a b)
  let ordered := MergeBudget.sort le (rawEvents n)
  let ops := backend rs
  have he : ordered.1 = sortedEvents rs := (MergeBudget.sort_spec le (rawEvents n)).1
  have work : ordered.2 ≤ 2*n * Nat.clog 2 (2*n) := by
    have length : (rawEvents n).length = 2*n := by simpa [sortedEvents] using events_length rs
    simpa [ordered, length] using (MergeBudget.sort_spec le (rawEvents n)).2
  have sweep := detect_spec rs proper
  change ((RectangleSweep.sweep ops ops.empty ordered.1).1 = true ↔ _) ∧
    ordered.2 + (RectangleSweep.sweep ops ops.empty ordered.1).2 ≤ _
  rw [he, Nat.mul_add]
  exact ⟨sweep.1, Nat.add_le_add work sweep.2⟩

end CLRS.Augment.RectangleSweep
