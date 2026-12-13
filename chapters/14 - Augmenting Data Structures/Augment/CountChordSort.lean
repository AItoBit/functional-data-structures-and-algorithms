import Augment.CountPairs

namespace CLRS.Augment.CountPairs

variable {α σ : Type*} [LinearOrder α]

theorem interleaves_symm (a b : Chord α) : Interleaves a b ↔ Interleaves b a := by
  exact or_comm

theorem chordPairs_perm {as bs : List (Chord α)} (p : as.Perm bs) :
    chordPairs as = chordPairs bs := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [chordPairs, ih]
    rw [(p.filter _).length_eq]
  | swap a b xs =>
    simp only [chordPairs,List.filter_cons]
    have eq : decide (Interleaves a b) = decide (Interleaves b a) := by
      simp only [interleaves_symm a b]
    rw [eq]
    split <;> (try simp) <;> omega
  | trans p q hp hq => exact hp.trans hq

omit [LinearOrder α] in
theorem endpoint_perm {as bs : List (Chord α)} (p : as.Perm bs) :
    (endpoints as).Perm (endpoints bs) :=
  p.flatMap_right _

omit [LinearOrder α] in
theorem fresh_lo (x : Chord α) (xs : List (Chord α))
    (h : (endpoints (x :: xs)).Nodup) : ∀ y ∈ xs, x.lo ≠ y.lo := by
  intro y hy eq
  have hn := (List.nodup_cons.mp (show (x.lo :: x.hi :: endpoints xs).Nodup from h)).1
  apply hn
  exact List.mem_cons_of_mem _ (eq.symm ▸ lo_mem_endpoints y xs hy)

theorem chord_strict (xs : List (Chord α)) (ord : xs.Pairwise (fun a b => b.lo ≤ a.lo))
    (h : (endpoints xs).Nodup) : xs.Pairwise (fun a b => b.lo < a.lo) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨le, hp⟩ := List.pairwise_cons.mp ord
    have nd := (List.nodup_cons.mp (List.nodup_cons.mp
      (show (x.lo :: x.hi :: endpoints xs).Nodup from h)).2).2
    exact .cons (fun y hy => lt_of_le_of_ne (le y hy) (Ne.symm (fresh_lo x xs h y hy))) (ih hp nd)

def sortedChords (xs : List (Chord α)) : List (Chord α) :=
  xs.mergeSort fun a b => decide (b.lo ≤ a.lo)

theorem sortedChords_perm (xs : List (Chord α)) : (sortedChords xs).Perm xs :=
  List.mergeSort_perm _ _

theorem sortedChords_order (xs : List (Chord α)) :
    (sortedChords xs).Pairwise (fun a b => b.lo ≤ a.lo) := by
  simpa [sortedChords] using List.sorted_mergeSort
    (le := fun (a b : Chord α) => decide (b.lo ≤ a.lo))
    (fun a b c ab bc => decide_eq_true ((of_decide_eq_true bc).trans (of_decide_eq_true ab)))
    (fun a b => by simpa using le_total b.lo a.lo) xs

def countIntersections (ops : RankOps α σ) (xs : List (Chord α)) : ℕ × ℕ :=
  (chordWalk ops (sortedChords xs)).2

/-- Sorting by opening endpoint, then sweeping once. The second result
accounts for the augmented-tree operations after sorting. -/
theorem countIntersections_spec (ops : RankOps α σ) (xs : List (Chord α))
    (distinct : (endpoints xs).Nodup) (proper : ∀ x ∈ xs, x.lo < x.hi) :
    (countIntersections ops xs).1 = chordPairs xs ∧
      (countIntersections ops xs).2 ≤ xs.length * (6 * Nat.log 2 (xs.length+1) + 6) := by
  let ys := sortedChords xs
  have p := sortedChords_perm xs
  have dn := (endpoint_perm p).nodup_iff.mpr distinct
  have ord := chord_strict ys (sortedChords_order xs) dn
  have e := (chordWalk_correct ops ys ord dn (fun x hx => proper x (p.mem_iff.mp hx))).2
  exact ⟨e.trans (chordPairs_perm p), by simpa only [countIntersections,p.length_eq] using chordWalk_bound ops (sortedChords xs)⟩

end CLRS.Augment.CountPairs
