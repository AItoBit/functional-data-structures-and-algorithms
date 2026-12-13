import Greedy.Deadlines

namespace CLRS.Greedy.Deadlines
open Finset
open scoped BigOperators

variable (d : E → ℕ)

def read (a : Array ℕ) (k : ℕ) := a[k]?.getD 0

def inc (a : Array ℕ) (i : ℕ) := a.setIfInBounds i (read a i + 1)

def histogram (cap : ℕ) (tasks : List E) (a : Array ℕ) : Array ℕ :=
  tasks.foldl (fun bins x => inc bins (min cap (d x))) a

theorem histogram_spec (cap : ℕ) (tasks : List E) (a : Array ℕ) (ha : cap < a.size) :
    (histogram d cap tasks a).size = a.size ∧
    ∀ k, read (histogram d cap tasks a) k =
      read a k + tasks.countP (fun x => min cap (d x) == k) := by
  induction tasks generalizing a with
  | nil => simp [histogram]
  | cons x xs ih =>
    let j := min cap (d x)
    have small : j < a.size := (min_le_left _ _).trans_lt ha
    obtain ⟨len,reads⟩ := ih (inc a j) (by simpa [inc] using ha)
    change (histogram d cap xs (inc a j)).size = a.size ∧ _
    refine ⟨by simpa [inc] using len, fun k => ?_⟩
    change read (histogram d cap xs (inc a j)) k =
      read a k + (x::xs).countP (fun x => min cap (d x) == k)
    rw [reads, List.countP_cons]
    by_cases eq : j = k
    · have sk : k < a.size := eq ▸ small
      simp [read, inc, Array.getElem?_setIfInBounds, small, sk, eq, show min cap (d x) = k from eq, Nat.add_right_comm]; omega
    · simp [read, inc, Array.getElem?_setIfInBounds, small, eq, show min cap (d x) ≠ k from eq]

/-- One write per task into an array of n+1 deadline buckets. -/
def bins (tasks : List E) : Array ℕ :=
  histogram d tasks.length tasks (Array.replicate (tasks.length+1) 0)

theorem bins_spec (tasks : List E) (k : ℕ) :
    read (bins d tasks) k = tasks.countP (fun x => min tasks.length (d x) == k) := by
  have eq := (histogram_spec d tasks.length tasks (Array.replicate (tasks.length+1) 0) (by simp)).2 k
  by_cases hk : k < tasks.length+1 <;> simpa [bins,read,Array.getElem?_replicate,hk] using eq

theorem count_prefix (tasks : List E) (cap t : ℕ) :
    (∑ k ∈ range t, tasks.countP (fun x => min cap (d x) == k)) =
      tasks.countP (fun x => decide (min cap (d x) < t)) := by
  induction tasks with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, beq_iff_eq, decide_eq_true_eq]
    rw [sum_add_distrib, ih, sum_ite_eq]
    simp [mem_range]

theorem prefix_load [DecidableEq E] (tasks : List E) (nd : tasks.Nodup) {t : ℕ}
    (ht : t < tasks.length) :
    (∑ k ∈ range (t+1), read (bins d tasks) k) = load d tasks.toFinset t := by
  simp_rw [bins_spec]
  rw [count_prefix]
  have e (x : E) : min tasks.length (d x) < t+1 ↔ d x ≤ t := by
    constructor
    · intro h
      by_contra! h'
      have : t+1 ≤ min tasks.length (d x) := le_min (by omega) h'
      omega
    · intro h
      exact (min_le_right _ _).trans_lt (by omega)
  simp_rw [e]
  have filterEq : (tasks.filter (fun x => decide (d x ≤ t))).toFinset =
      tasks.toFinset.filter (fun x => d x ≤ t) := by
    rw [List.toFinset_filter]
    simp
  rw [load, ← filterEq, List.toFinset_card_of_nodup (nd.filter _)]
  rw [List.countP_eq_length_filter]

/-- Running prefix-count scan. Its cost is one constant-size step per
remaining bucket, with a bound even when it terminates early. -/
def prefixCheck (bins : Array ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, j, count =>
    let total := count + read bins j
    decide (total ≤ j) && prefixCheck bins n (j+1) total

theorem prefixCheck_spec (a : Array ℕ) (n j : ℕ) :
    prefixCheck a n j (∑ k ∈ range j, read a k) = true ↔
      ∀ t, j ≤ t → t < j+n → (∑ k ∈ range (t+1), read a k) ≤ t := by
  induction n generalizing j with
  | zero => simp [prefixCheck]; omega
  | succ n ih =>
    simp only [prefixCheck, Bool.and_eq_true, decide_eq_true_eq]
    rw [← sum_range_succ, ih]
    constructor
    · intro ⟨h,hh⟩ t low high
      by_cases eq : t = j
      · simpa [eq] using h
      · exact hh t (by omega) (by omega)
    · intro h
      exact ⟨h j (le_refl _) (by omega),fun t lo hi => h t (by omega) (by omega)⟩

def feasible (tasks : List E) : Bool :=
  prefixCheck (bins d tasks) tasks.length 0 0

theorem feasible_spec [DecidableEq E] (tasks : List E) (nd : tasks.Nodup) :
    feasible d tasks = true ↔ Independent d tasks.toFinset := by
  unfold feasible Independent
  simpa only [range_zero,sum_empty] using
    (prefixCheck_spec (bins d tasks) tasks.length 0).trans
      ⟨fun h t => by
        by_cases ht : t < tasks.length
        · rw [← prefix_load d tasks nd ht]
          exact h t (Nat.zero_le _) (by simpa using ht)
        · exact (load_le_card d _ _).trans
            (by rw [List.toFinset_card_of_nodup nd]; omega),
        fun h t _ ht => by rw [prefix_load d tasks nd (by simpa using ht)]; exact h t⟩

def testWork (n : ℕ) := n + (n+1)
theorem testWork_exact (n : ℕ) : testWork n = 2*n+1 := by simp [testWork]; omega

/-- List implementation of the greedy scan, using the two-pass histogram
independence test. -/
def scanList : List E → List E → List E
  | [], init => init
  | x :: xs, init => scanList xs (if feasible d (x::init) then x::init else init)

theorem scanList_refines [DecidableEq E] (xs A : List E) (nd : (xs ++ A).Nodup) :
    (scanList d xs A).toFinset =
      @FiniteMatroid.scan E _ (system d) (decIndep d) xs A.toFinset := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    have nd' : (xs ++ x::A).Nodup := List.perm_middle.nodup_iff.mpr nd
    have ndA : (x :: A).Nodup := nd.sublist ((List.sublist_append_right xs A).cons₂ x)
    have test : feasible d (x :: A) = true ↔ Independent d (insert x A.toFinset) := by
      simpa only [List.toFinset_cons] using feasible_spec d (x::A) ndA
    rw [scanList,FiniteMatroid.scan]
    change (scanList d xs (if feasible d (x::A) then x::A else A)).toFinset = _
    by_cases h : Independent d (insert x A.toFinset)
    · have h' : (system d).Indep (insert x A.toFinset) := h
      rw [if_pos (test.mpr h),if_pos h']
      simpa only [List.toFinset_cons] using ih (x::A) nd'
    · have h' : ¬ (system d).Indep (insert x A.toFinset) := h
      rw [if_neg (fun e => h (test.mp e)),if_neg h']
      exact ih A nd.tail

def accepted (p : E → ℕ) (ground : List E) :=
  scanList d (ground.mergeSort (fun a b => decide (p b ≤ p a))) []

theorem accepted_refines [DecidableEq E] (p : E → ℕ) (ground : List E) (nd : ground.Nodup) :
    (accepted d p ground).toFinset = early d p ground := by
  apply scanList_refines
  simpa using (List.mergeSort_perm ground (fun a b => decide (p b ≤ p a))).nodup_iff.mpr nd

def canonical [DecidableEq E] (p : E → ℕ) (ground : List E) : List E :=
  let chosen := accepted d p ground
  chosen.mergeSort (fun a b => decide (d a ≤ d b)) ++ ground.filter (fun x => decide (x ∉ chosen))

theorem scanList_nodup (xs A : List E) (nd : (xs ++ A).Nodup) :
    (scanList d xs A).Nodup := by
  induction xs generalizing A with
  | nil => exact nd
  | cons x xs ih =>
    unfold scanList
    split
    · exact ih (x::A) (List.perm_middle.nodup_iff.mpr nd)
    · exact ih A nd.tail

theorem canonical_early [DecidableEq E] (p : E → ℕ) (ground : List E) (nd : ground.Nodup) :
    let chosen := accepted d p ground
    let sorted := chosen.mergeSort (fun a b => decide (d a ≤ d b))
    sorted.toFinset = early d p ground ∧ sorted.Nodup ∧ OnTime d sorted := by
  dsimp only
  let chosen := accepted d p ground
  let sorted := chosen.mergeSort (fun a b => decide (d a ≤ d b))
  have pchosen : (ground.mergeSort (fun a b => decide (p b ≤ p a))).Perm ground :=
    List.mergeSort_perm _ _
  have psorted : sorted.Perm chosen := List.mergeSort_perm _ _
  have chosenNd : chosen.Nodup :=
    scanList_nodup d _ _ (by simpa using pchosen.nodup_iff.mpr nd)
  have sortNd := psorted.nodup_iff.mpr chosenNd
  have sortEq : sorted.toFinset = early d p ground := by
    rw [← accepted_refines d p ground nd]
    ext x
    simpa [chosen] using psorted.mem_iff
  have order : sorted.Pairwise (fun a b => d a ≤ d b) := by
    simpa [sorted] using List.sorted_mergeSort
      (le := fun (a b : E) => decide (d a ≤ d b))
      (fun a b c h k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k)))
      (fun a b => by simpa using le_total (d a) (d b)) chosen
  have feasible : Independent d sorted.toFinset := by
    rw [sortEq]
    exact (early_optimal d p ground ∅ (by simp [Independent,load]) (empty_subset _)).1
  exact ⟨sortEq,sortNd,deadlineOrder_onTime d sorted sortNd order feasible⟩

theorem canonical_perm [DecidableEq E] (p : E → ℕ) (ground : List E) (nd : ground.Nodup) :
    (canonical d p ground).Perm ground := by
  let chosen := accepted d p ground
  let sorted := chosen.mergeSort (fun a b => decide (d a ≤ d b))
  let late := ground.filter (fun x => decide (x ∉ chosen))
  have sortedSpec := canonical_early d p ground nd
  change sorted.toFinset = early d p ground ∧ sorted.Nodup ∧ OnTime d sorted at sortedSpec
  have perm : sorted.Perm chosen := List.mergeSort_perm _ _
  have sub : sorted.toFinset ⊆ ground.toFinset := by
    rw [sortedSpec.1]
    exact (early_optimal d p ground ∅ (by simp [Independent,load]) (empty_subset _)).2.1
  change (sorted ++ late).Perm ground
  refine List.perm_of_nodup_nodup_toFinset_eq ?_ nd ?_
  · rw [List.nodup_append]
    refine ⟨sortedSpec.2.1, nd.filter _,?_⟩
    intro x hsort hlate
    exact (of_decide_eq_true (List.mem_filter.mp hlate).2) (perm.mem_iff.mp hsort)
  · ext x
    simp only [List.mem_toFinset,List.mem_append]
    constructor
    · rintro (hs | hl)
      · exact List.mem_toFinset.mp (sub (List.mem_toFinset.mpr hs))
      · exact (List.mem_filter.mp hl).1
    · intro hg
      by_cases hc : x ∈ chosen
      · exact Or.inl (perm.mem_iff.mpr hc)
      · exact Or.inr (List.mem_filter.mpr ⟨hg,decide_eq_true hc⟩)

-- CLRS Exercise 16.5-1. The input labels are zero-based.
#eval (accepted figDeadline figPenalty (List.finRange 7)).map Fin.val
#eval (canonical figDeadline figPenalty (List.finRange 7)).map Fin.val

end CLRS.Greedy.Deadlines
