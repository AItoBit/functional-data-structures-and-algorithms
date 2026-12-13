import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith

namespace CLRS.Greedy.UnitCover

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

def Covers (xs starts : List R) : Prop :=
  ∀ x ∈ xs, ∃ l ∈ starts, l ≤ x ∧ x ≤ l+1

def remain (x : R) (xs : List R) := xs.filter (fun y => decide (x+1 < y))

omit [IsStrictOrderedRing R] in
theorem mem_remain (x y : R) (xs : List R) :
    y ∈ remain x xs ↔ y ∈ xs ∧ x+1 < y := by simp [remain]

def specRun : List R → List R
  | [] => []
  | x :: xs => x :: specRun (remain x xs)
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le ..))

def scan (bound : R) : List R → List R
  | [] => []
  | x :: xs => if bound < x then x :: scan (x+1) xs else scan bound xs

theorem scan_refines (bound : R) (xs : List R) :
    scan bound xs = specRun (xs.filter fun x => decide (bound < x)) := by
  induction xs generalizing bound with
  | nil => simp [scan, specRun]
  | cons x xs ih =>
    by_cases h : bound < x
    · have eq : remain x (xs.filter fun y => decide (bound < y)) =
          xs.filter (fun y => decide (x+1 < y)) := by
        unfold remain
        rw [List.filter_filter]
        apply List.filter_congr
        intro y _
        have hh : x+1 < y → bound < y := fun h' => h.trans ((lt_add_of_pos_right x zero_lt_one).trans h')
        by_cases hy : x+1 < y <;> simp [hy, hh]
      rw [scan, if_pos h]
      simp only [List.filter_cons, decide_eq_true h, if_true]
      rw [specRun, eq, ih]
    · simp [scan, h, ih]

def coverSorted : List R → List R
  | [] => []
  | x :: xs => x :: scan (x+1) xs

theorem coverSorted_spec (xs : List R) : coverSorted xs = specRun xs := by
  cases xs with
  | nil => simp [coverSorted, specRun]
  | cons x xs => simp [coverSorted, specRun, scan_refines, remain]

theorem covers_sorted (xs : List R) (h : xs.Pairwise (· ≤ ·)) : Covers xs (specRun xs) := by
  cases xs with
  | nil => intro x hx; simp at hx
  | cons x xs =>
    rw [specRun]
    have ord := (List.pairwise_cons.mp h)
    have sortedR : (remain x xs).Pairwise (· ≤ ·) := ord.2.sublist List.filter_sublist
    have rec := covers_sorted (remain x xs) sortedR
    intro y hy
    rcases List.mem_cons.mp hy with ey | hy
    · subst y
      exact ⟨_, by simp, le_rfl, (lt_add_of_pos_right x zero_lt_one).le⟩
    · by_cases far : x+1 < y
      · obtain ⟨l,hl,e,f⟩ := rec y ((mem_remain ..).mpr ⟨hy,far⟩)
        exact ⟨l,List.mem_cons_of_mem _ hl,e,f⟩
      · exact ⟨x,by simp,ord.1 y hy,le_of_not_gt far⟩
termination_by xs.length
decreasing_by all_goals (simp_wf; try subst_vars; exact Nat.lt_succ_of_le (List.length_filter_le ..))

theorem minimal_sorted (xs starts : List R) (h : xs.Pairwise (· ≤ ·)) (covers : Covers xs starts) :
    (specRun xs).length ≤ starts.length := by
  cases xs with
  | nil => simp [specRun]
  | cons x xs =>
    obtain ⟨l,hl,lx,xl⟩ := covers x (by simp)
    let rest := starts.erase l
    have length : rest.length+1 = starts.length := by
      have h₁ := List.length_erase_of_mem hl
      have h₂ := List.length_pos_of_mem hl
      unfold rest
      omega
    have sortedR : (remain x xs).Pairwise (· ≤ ·) := h.tail.sublist List.filter_sublist
    have coverR : Covers (remain x xs) rest := by
      intro y hy
      obtain ⟨hy, far⟩ := (mem_remain ..).mp hy
      obtain ⟨r, hr, ry, yr⟩ := covers y (List.mem_cons_of_mem _ hy)
      have ne : r ≠ l := by
        intro e
        subst r
        exact (not_lt_of_ge (yr.trans (add_le_add_right lx 1))) far
      exact ⟨r, List.mem_erase_of_ne ne |>.mpr hr, ry, yr⟩
    rw [specRun, List.length_cons, ← length]
    exact Nat.succ_le_succ (minimal_sorted (remain x xs) rest sortedR coverR)
termination_by xs.length
decreasing_by all_goals (simp_wf; try subst_vars; exact Nat.lt_succ_of_le (List.length_filter_le ..))

def sorted (xs : List R) := xs.mergeSort (fun a b => decide (a ≤ b))

def cover (xs : List R) := coverSorted (sorted xs)

theorem cover_optimal (xs : List R) :
    Covers xs (cover xs) ∧ ∀ cs, Covers xs cs → (cover xs).length ≤ cs.length := by
  have perm : (sorted xs).Perm xs := List.mergeSort_perm _ _
  have ordered : (sorted xs).Pairwise (· ≤ ·) := by
    simpa [sorted] using List.sorted_mergeSort
      (le := fun (a b : R) => decide (a ≤ b))
      (fun a b c ab bc => decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
      (fun a b => by simpa using le_total a b) xs
  rw [cover, coverSorted_spec]
  refine ⟨fun x hx => covers_sorted _ ordered x (perm.mem_iff.mpr hx), ?_⟩
  intro cs h
  exact minimal_sorted _ cs ordered (fun x hx => h x (perm.mem_iff.mp hx))

/-- The scan makes one boundary test per remaining point. -/
def scanVisits (bound : R) : List R → ℕ
  | [] => 0
  | x::xs => 1 + scanVisits (if bound < x then x+1 else bound) xs

omit [IsStrictOrderedRing R] in
theorem scanVisits_exact (bound : R) (xs : List R) : scanVisits bound xs = xs.length := by
  induction xs generalizing bound with
  | nil => rfl
  | cons x xs ih => simp [scanVisits, ih, Nat.add_comm]

end CLRS.Greedy.UnitCover
