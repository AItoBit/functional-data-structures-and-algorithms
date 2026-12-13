import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CLRS.Greedy.FiniteMatroid

open scoped BigOperators
open Finset

structure System (E : Type*) [DecidableEq E] where
  Indep : Finset E → Prop
  empty : Indep ∅
  mono : ∀ {A B}, A ⊆ B → Indep B → Indep A
  exchange : ∀ {A B}, Indep A → Indep B → A.card < B.card →
    ∃ x ∈ B, x ∉ A ∧ Indep (insert x A)

variable [DecidableEq E] (M : System E)

/-- The supplied ground list dictates the scan order. -/
def scan [DecidablePred M.Indep] : List E → Finset E → Finset E
  | [], init => init
  | x :: xs, init => scan xs (if M.Indep (insert x init) then insert x init else init)

variable [DecidablePred M.Indep]

theorem scan_contains (xs : List E) (A : Finset E) : A ⊆ scan M xs A := by
  induction xs generalizing A with
  | nil => exact Subset.rfl
  | cons x xs ih =>
    rw [scan]
    split
    · exact (subset_insert _ _).trans (ih _)
    · exact ih _

theorem scan_inside (xs : List E) (A : Finset E) : scan M xs A ⊆ A ∪ xs.toFinset := by
  induction xs generalizing A with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan]
    split
    · intro z hz
      have e := ih (insert x A) hz
      simp only [mem_union, mem_insert, List.toFinset_cons] at e ⊢
      tauto
    · intro z hz
      have e := ih A hz
      simp only [mem_union, mem_insert, List.toFinset_cons] at e ⊢
      tauto

theorem scan_indep (xs : List E) (A : Finset E) (h : M.Indep A) :
    M.Indep (scan M xs A) := by
  induction xs generalizing A with
  | nil => exact h
  | cons x xs ih =>
    rw [scan]
    split <;> rename_i hh
    · exact ih _ hh
    · exact ih _ h

theorem scan_maximal (xs : List E) (A : Finset E) (z : E) (hz : z ∈ xs)
    (out : M.Indep (insert z (scan M xs A))) : z ∈ scan M xs A := by
  induction xs generalizing A with
  | nil => simp at hz
  | cons x xs ih =>
    rw [scan] at out ⊢
    split <;> rename_i hc
    · simp only [if_pos hc] at out
      rcases List.mem_cons.mp hz with rfl | hz
      · exact scan_contains M _ _ (mem_insert_self _ _)
      · exact ih _ hz out
    · simp only [if_neg hc] at out
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (hc (M.mono (insert_subset (mem_insert_self _ _) ((scan_contains M _ _).trans (subset_insert _ _))) out)).elim
      · exact ih _ hz out

theorem cardinal_best (xs : List E) (B : Finset E) (hb : M.Indep B)
    (inside : B ⊆ xs.toFinset) : B.card ≤ (scan M xs ∅).card := by
  by_contra! h
  obtain ⟨x,hx,notMem,can⟩ := M.exchange (scan_indep M xs _ M.empty) hb h
  exact notMem (scan_maximal M xs ∅ x (List.mem_toFinset.mp (inside hx)) can)

theorem low_scan (w : E → ℕ) (k : ℕ) (xs : List E) (A : Finset E)
    (h : ∀ x ∈ xs, w x ≤ k) :
    (scan M xs A).filter (fun x => k < w x) = A.filter (fun x => k < w x) := by
  ext x
  simp only [mem_filter]
  constructor
  · intro ⟨hx,hw⟩
    exact ⟨(mem_union.mp (scan_inside M xs A hx)).resolve_right
      (fun hh => (Nat.not_lt_of_ge (h x (List.mem_toFinset.mp hh))) hw), hw⟩
  · intro ⟨hx,hw⟩
    exact ⟨scan_contains M xs A hx, hw⟩

theorem threshold_scan (w : E → ℕ) (k : ℕ) (xs : List E) (A : Finset E)
    (ord : xs.Pairwise (fun a b => w b ≤ w a)) (hi : ∀ x ∈ A, k < w x) :
    (scan M xs A).filter (fun x => k < w x) =
      scan M (xs.filter (fun x => decide (k < w x))) A := by
  induction xs generalizing A with
  | nil =>
    simp only [scan, List.filter_nil]
    exact filter_true_of_mem hi
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : k < w x
    · simp only [List.filter_cons, decide_eq_true h, if_true, scan]
      split
      · apply ih _ tail
        intro z hz
        exact (mem_insert.mp hz).elim (fun e => e.symm ▸ h) (hi _)
      · exact ih _ tail hi
    · have low : ∀ y ∈ x :: xs, w y ≤ k := by
        intro y hy
        exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ Nat.le_of_not_gt h)
          (fun hy => (first _ hy).trans (Nat.le_of_not_gt h))
      rw [low_scan M w k _ _ low, filter_true_of_mem hi]
      have eq : (x :: xs).filter (fun z => decide (k < w z)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have hmem := List.mem_filter.mp hz
        exact (Nat.not_lt_of_ge (low z hmem.1)) (of_decide_eq_true hmem.2)
      rw [eq, scan]

theorem threshold_best (w : E → ℕ) (k : ℕ) (xs : List E) (B : Finset E)
    (ord : xs.Pairwise (fun a b => w b ≤ w a)) (hb : M.Indep B)
    (inside : B ⊆ xs.toFinset) :
    (B.filter (fun x => k < w x)).card ≤ ((scan M xs ∅).filter (fun x => k < w x)).card := by
  rw [threshold_scan M w k xs ∅ ord (by simp)]
  apply cardinal_best M _ _ (M.mono (filter_subset _ _) hb)
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (inside hx), decide_eq_true h⟩)

omit [DecidableEq E] in
/-- Express natural weights as the sum of the cardinalities of integer
threshold sets. -/
theorem sum_thresholds (w : E → ℕ) (K : ℕ) (A : Finset E)
    (h : ∀ x ∈ A, w x ≤ K) :
    (∑ x ∈ A, w x) = ∑ k ∈ range K, (A.filter (fun x => k < w x)).card := by
  calc
    _ = ∑ x ∈ A, ∑ k ∈ range K, if k < w x then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      have e : (range K).filter (fun k => k < w x) = range (w x) := by
        ext k
        simp only [mem_filter, mem_range]
        exact ⟨fun z => z.2, fun z => ⟨z.trans_le (h x hx),z⟩⟩
      simp [e]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      simp

/-- Greedy maximizes total weight for all independent subsets of the ground
list. No positivity assumption is needed on natural weights. -/
theorem sorted_scan_optimal (w : E → ℕ) (xs : List E) (B : Finset E)
    (ord : xs.Pairwise (fun a b => w b ≤ w a)) (hb : M.Indep B)
    (inside : B ⊆ xs.toFinset) :
    (∑ x ∈ B, w x) ≤ ∑ x ∈ scan M xs ∅, w x := by
  let K := ∑ x ∈ xs.toFinset, w x
  have cap (x : E) (hx : x ∈ xs.toFinset) : w x ≤ K :=
    single_le_sum (fun _ _ => Nat.zero_le _) hx
  rw [sum_thresholds w K B (fun x hx => cap x (inside hx)),
    sum_thresholds w K _ (fun x hx => cap x (by simpa using scan_inside M xs ∅ hx))]
  exact sum_le_sum (fun k _ => threshold_best M w k xs B ord hb inside)

def greedy (w : E → ℕ) (xs : List E) :=
  scan M (xs.mergeSort (fun a b => decide (w b ≤ w a))) ∅

theorem greedy_optimal (w : E → ℕ) (xs : List E) (B : Finset E)
    (hb : M.Indep B) (inside : B ⊆ xs.toFinset) :
    M.Indep (greedy M w xs) ∧ greedy M w xs ⊆ xs.toFinset ∧
      (∑ x ∈ B, w x) ≤ ∑ x ∈ greedy M w xs, w x := by
  let ys := xs.mergeSort (fun a b => decide (w b ≤ w a))
  have p : ys.Perm xs := List.mergeSort_perm _ _
  have g : ys.toFinset = xs.toFinset := by ext x; simpa using p.mem_iff
  have o : ys.Pairwise (fun a b => w b ≤ w a) := by
    simpa [ys] using List.sorted_mergeSort
      (le := fun (a b : E) => decide (w b ≤ w a))
      (fun a b c h k => decide_eq_true ((of_decide_eq_true k).trans (of_decide_eq_true h)))
      (fun a b => by simpa using le_total (w b) (w a)) xs
  refine ⟨scan_indep M ys _ M.empty, ?_, sorted_scan_optimal M w ys B o hb (by rwa [g])⟩
  simpa [greedy,ys,g] using scan_inside M ys ∅

end CLRS.Greedy.FiniteMatroid
