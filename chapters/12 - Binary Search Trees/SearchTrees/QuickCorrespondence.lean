import SearchTrees.RandomDepth

namespace CLRS.SearchTrees.QuickCorrespondence

variable {α : Type*} [LinearOrder α]

/-- Comparison records contain the earlier pivot or ancestor, followed by
the item compared against it. -/
abbrev Trace (α : Type*) := List (α × α)

def below (p : α) (xs : List α) := xs.filter (fun x => decide (x < p))
def above (p : α) (xs : List α) := xs.filter (fun x => !(decide (x < p)))
def atRoot (p : α) (xs : List α) : Trace α := xs.map (fun x => (p,x))

/-- The chapter's equal-key convention chooses the right child. Each call
records the key pairs of the comparisons it actually performs. -/
def insert (x : α) : Tree α → Tree α × Trace α
  | .empty => (.node .empty x .empty, [])
  | .node l p r =>
    if x < p then
      let out := insert x l
      (.node out.1 p r, (p,x) :: out.2)
    else
      let out := insert x r
      (.node l p out.1, (p,x) :: out.2)

def run (t : Tree α) : List α → Tree α × Trace α
  | [] => (t, [])
  | x :: xs =>
    let step := insert x t
    let tail := run step.1 xs
    (tail.1, step.2 ++ tail.2)

/-- First-pivot quicksort with a stable partition. Each unprocessed child
list retains exactly its original relative order. -/
def quick : List α → List α × Trace α
  | [] => ([], [])
  | p :: xs =>
    let l := quick (below p xs)
    let r := quick (above p xs)
    (l.1 ++ p :: r.1, atRoot p xs ++ l.2 ++ r.2)
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem run_node (l : Tree α) (p : α) (r : Tree α) (xs : List α) :
    let a := run l (below p xs)
    let b := run r (above p xs)
    (run (.node l p r) xs).1 = .node a.1 p b.1 ∧
      (run (.node l p r) xs).2.Perm (atRoot p xs ++ a.2 ++ b.2) := by
  induction xs generalizing l r with
  | nil => simp [run, below, above, atRoot]
  | cons x xs ih =>
    by_cases h : x < p
    · simp only [run, insert, if_pos h, below, above, List.filter_cons, h, decide_true,
        Bool.not_true, if_true, Bool.false_eq_true, if_false, atRoot, List.map_cons,
        List.cons_append]
      obtain ⟨hl, ht⟩ := ih (insert x l).1 r
      simp only [below, above, atRoot] at hl ht
      refine ⟨hl, List.Perm.cons _ ?_⟩
      exact (ht.append_left (insert x l).2).trans
        (by simpa only [List.append_assoc] using
          (List.perm_append_comm_assoc (insert x l).2 (xs.map (fun y => (p,y)))
            ((run (insert x l).1 (xs.filter fun y => decide (y < p))).2 ++
              (run r (xs.filter fun y => !decide (y < p))).2)))
    · simp only [run, insert, if_neg h, below, above, List.filter_cons, h, decide_false,
        Bool.not_false, if_true, Bool.false_eq_true, if_false, atRoot, List.map_cons,
        List.cons_append]
      obtain ⟨hl, ht⟩ := ih l (insert x r).1
      simp only [below, above, atRoot] at hl ht
      refine ⟨hl, List.Perm.cons _ ?_⟩
      exact (ht.append_left (insert x r).2).trans
        (by simpa only [List.append_assoc] using
          (List.perm_append_comm_assoc (insert x r).2
            ((xs.map (fun y => (p,y))) ++
              (run l (xs.filter fun y => decide (y < p))).2)
            (run (insert x r).1 (xs.filter fun y => !decide (y < p))).2))

theorem quick_run (xs : List α) :
    (quick xs).1 = inorder (run .empty xs).1 ∧
      (quick xs).2.Perm (run .empty xs).2 := by
  induction xs using (measure (fun xs : List α => xs.length)).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => simp [quick, run, inorder]
    | cons p xs =>
      rw [quick, run]
      change _ = inorder (run (.node .empty p .empty) xs).1 ∧
        (atRoot p xs ++ (quick (below p xs)).2 ++ (quick (above p xs)).2).Perm
          (run (.node .empty p .empty) xs).2
      have ⟨et, ep⟩ := run_node (.empty : Tree α) p .empty xs
      have lo := ih (below p xs) (show (below p xs).length < (p :: xs).length from
        Nat.lt_succ_of_le (List.length_filter_le _ _))
      have hi := ih (above p xs) (show (above p xs).length < (p :: xs).length from
        Nat.lt_succ_of_le (List.length_filter_le _ _))
      refine ⟨?_, ?_⟩
      · rw [et, inorder, lo.1, hi.1]
      · exact (((List.Perm.refl _).append lo.2).append hi.2).trans ep.symm

theorem partition_perm (p : α) (xs : List α) : (below p xs ++ above p xs).Perm xs := by
  induction xs with
  | nil => simp [below, above]
  | cons x xs ih =>
    have h := ih.cons x
    by_cases hp : x < p
    · simpa [below, above, hp] using h
    · simp [below, above, hp]
      exact List.perm_middle.trans h

theorem quick_spec (xs : List α) :
    (quick xs).1.Perm xs ∧ (quick xs).1.Pairwise (· ≤ ·) := by
  induction xs using (measure (fun xs : List α => xs.length)).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => simp [quick]
    | cons p xs =>
      rw [quick]
      let l := below p xs
      let r := above p xs
      have lo := ih l (show l.length < (p :: xs).length from
        Nat.lt_succ_of_le (List.length_filter_le _ _))
      have hi := ih r (show r.length < (p :: xs).length from
        Nat.lt_succ_of_le (List.length_filter_le _ _))
      have ll (x) (hx : x ∈ (quick l).1) : x ≤ p := by
        have h := lo.1.mem_iff.mp hx
        have : x < p := by simpa [l, below] using (List.mem_filter.mp h).2
        exact this.le
      have rr (x) (hx : x ∈ (quick r).1) : p ≤ x := by
        have h := hi.1.mem_iff.mp hx
        have : ¬ x < p := by simpa [r, above] using (List.mem_filter.mp h).2
        exact le_of_not_gt this
      refine ⟨(lo.1.append_cons p hi.1).trans
        (List.perm_middle.trans ((partition_perm p xs).cons p)), ?_⟩
      rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨lo.2, ⟨rr, hi.2⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ll x hx
      · exact (ll x hx).trans (rr y hy)

theorem insert_size (x : α) (t : Tree α) :
    size (insert x t).1 = size t + 1 := by
  induction t with
  | empty => rfl
  | node l p r hl hr =>
    by_cases h : x < p
    · simp [insert, h, size, hl]; omega
    · simp [insert, h, size, hr]; omega

theorem run_size (t : Tree α) (xs : List α) :
    size (run t xs).1 = size t + xs.length := by
  induction xs generalizing t with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run, ih, insert_size, List.length_cons]
    omega

/-- Each final ancestor/descendant relation corresponds to one insertion
comparison. This connects the path-length bound with the actual traces. -/
theorem quick_pathLength (xs : List α) :
    (quick xs).2.length = RandomDepth.pathLength (run .empty xs).1 := by
  induction xs using (measure (fun xs : List α => xs.length)).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => simp [quick, run, RandomDepth.pathLength]
    | cons p xs =>
      rw [quick, run]
      change (atRoot p xs ++ (quick (below p xs)).2 ++ (quick (above p xs)).2).length =
        RandomDepth.pathLength (run (.node .empty p .empty) xs).1
      have ⟨eq, _⟩ := run_node (.empty : Tree α) p .empty xs
      have lo := ih (below p xs) (show (below p xs).length < (p :: xs).length from
        Nat.lt_succ_of_le (List.length_filter_le _ _))
      have hi := ih (above p xs) (show (above p xs).length < (p :: xs).length from
        Nat.lt_succ_of_le (List.length_filter_le _ _))
      have partition_len := (partition_perm p xs).length_eq
      simp only [List.length_append] at partition_len
      simp [eq, RandomDepth.pathLength, run_size, size, lo, hi, atRoot]
      omega

theorem insertion_pathLength (xs : List α) :
    (run .empty xs).2.length = RandomDepth.pathLength (run .empty xs).1 :=
  (quick_run xs).2.length_eq.symm.trans (quick_pathLength xs)

end CLRS.SearchTrees.QuickCorrespondence
