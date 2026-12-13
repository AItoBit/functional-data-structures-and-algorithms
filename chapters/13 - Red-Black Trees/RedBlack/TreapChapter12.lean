import RedBlack.TreapTransport
import SearchTrees.RandomRates
import SearchTrees.PermutationDepth

namespace CLRS.RedBlack.Treap

open scoped BigOperators
open CLRS.SearchTrees.RandomHeight

private abbrev BST := CLRS.SearchTrees.Tree
private abbrev bstRun := @CLRS.SearchTrees.QuickCorrespondence.run

/-- Drop the priority fields to expose the ordinary binary search tree. -/
def keyTree : Tree κ π → BST κ
  | .empty => .empty
  | .node l x r => .node (keyTree l) x.1 (keyTree r)

@[simp] theorem keyTree_height (t : Tree κ π) : CLRS.SearchTrees.height (keyTree t) = height t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [keyTree, height, CLRS.SearchTrees.height, hl, hr]

@[simp] theorem keyTree_size (t : Tree κ π) : CLRS.SearchTrees.size (keyTree t) = size t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [keyTree, size, CLRS.SearchTrees.size, hl, hr]

variable {κ π : Type*} [LinearOrder κ] [LinearOrder π]

omit [LinearOrder π] in
theorem keyTree_plain (v : Entry κ π) (t : Tree κ π) :
    keyTree (plain v t) = (CLRS.SearchTrees.QuickCorrespondence.insert v.1 (keyTree t)).1 := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    simp only [plain, keyTree, CLRS.SearchTrees.QuickCorrespondence.insert]
    split <;> simp [keyTree, hl, hr]

omit [LinearOrder π] in
theorem keyTree_plain_build (t : Tree κ π) (xs : List (Entry κ π)) :
    keyTree (build plain t xs) = (bstRun (keyTree t) (xs.map Prod.fst)).1 := by
  induction xs generalizing t with
  | nil => rfl
  | cons v xs ih =>
    rw [show build plain t (v::xs) = build plain (plain v t) xs from rfl, ih, keyTree_plain]
    rfl

/-- In a uniform priority-rank sample p, p i is the key at priority rank i.
The arrival order is fixed in increasing key-rank order. -/
def arrivalRanks {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) : List (Entry κ π) :=
  List.ofFn fun i : Fin n => (keys i, priorities (p.symm i))

def sortedRanks {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) : List (Entry κ π) :=
  List.ofFn fun i : Fin n => (keys (p i), priorities i)

def rankTreap {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) : Tree κ π :=
  build (fun v t => (insert v t).1) .empty (arrivalRanks keys priorities p)

theorem rank_priority_order {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) :
    rankTreap keys priorities p = build plain .empty (sortedRanks keys priorities p) := by
  apply priority_order
  · intro a
    unfold arrivalRanks sortedRanks
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p.symm i, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, by simp⟩
  · rw [arrivalRanks, List.pairwise_ofFn]
    intro i j h
    exact fun eq => h.ne (keys.injective eq)
  · rw [arrivalRanks, List.pairwise_ofFn]
    intro i j h
    exact fun eq => h.ne (p.symm.injective (priorities.injective eq))
  · rw [sortedRanks, List.pairwise_ofFn]
    intro i j h
    exact fun eq => h.ne (p.injective (keys.injective eq))
  · rw [sortedRanks, List.pairwise_ofFn]
    intro i j h
    exact priorities.strictMono h

theorem rank_keyTree {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) :
    keyTree (rankTreap keys priorities p) =
      relabel keys (bstRun .empty (List.ofFn p)).1 := by
  rw [rank_priority_order, keyTree_plain_build]
  have e : (sortedRanks keys priorities p).map Prod.fst = (List.ofFn p).map keys := by
    rw [sortedRanks, List.map_ofFn, List.map_ofFn]
    rfl
  rw [e]
  exact relabel_run keys keys.strictMono .empty _

theorem rank_size {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) : size (rankTreap keys priorities p) = n := by
  rw [← keyTree_size, rank_keyTree, relabel_size, CLRS.SearchTrees.QuickCorrespondence.run_size]
  simp [CLRS.SearchTrees.size]

theorem rank_height {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π)
    (p : Equiv.Perm (Fin n)) :
    height (rankTreap keys priorities p) = CLRS.SearchTrees.height (bstRun .empty (List.ofFn p)).1 := by
  rw [← keyTree_height, rank_keyTree, relabel_height]

theorem expected_rank_height {n : ℕ} (hn : 0 < n) (keys : Fin n ↪o κ)
    (priorities : Fin n ↪o π) :
    expected (fun p : Equiv.Perm (Fin n) => (height (rankTreap keys priorities p) : ℝ)) =
      permutationHeight n + 1 := by
  rw [permutationHeight]
  change CLRS.SearchTrees.RandomFubini.mean (fun p : Equiv.Perm (Fin n) =>
      (height (rankTreap keys priorities p) : ℝ)) = _
  rw [← CLRS.SearchTrees.RandomFubini.mean_const (Ω := Equiv.Perm (Fin n)) (v := 1),
    ← CLRS.SearchTrees.RandomFubini.mean_add]
  apply congrArg CLRS.SearchTrees.RandomFubini.mean
  funext p
  have hp : (size (rankTreap keys priorities p) : ℕ) > 0 := by rw [rank_size]; exact hn
  have ht : 0 < height (rankTreap keys priorities p) := by
    generalize rankTreap keys priorities p = t at *
    cases t <;> simp_all [size, height]
  rw [← rank_height keys priorities p, Nat.cast_sub ht, Nat.cast_one, sub_add_cancel]

theorem expected_rank_height_bounds {n : ℕ} (hn : 0 < n) (keys : Fin n ↪o κ)
    (priorities : Fin n ↪o π) :
    let E := expected (fun p : Equiv.Perm (Fin n) => (height (rankTreap keys priorities p) : ℝ))
    Real.log ((n : ℝ)+1) / Real.log 2 ≤ E ∧
      E ≤ 1 + 3 * Real.log (n+3) / Real.log 2 := by
  constructor
  · rw [← CLRS.SearchTrees.RandomFubini.mean_const (Ω := Equiv.Perm (Fin n))
      (Real.log ((n : ℝ)+1) / Real.log 2)]
    apply expected_mono
    intro p
    have H := size_height (rankTreap keys priorities p)
    rw [rank_size] at H
    have D : ((n:ℝ)+1) ≤ (2:ℝ)^height (rankTreap keys priorities p) := by exact_mod_cast H
    have L := Real.log_le_log (show (0:ℝ) < (n:ℝ)+1 by positivity) D
    rw [Real.log_pow] at L
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr L
  · rw [expected_rank_height hn keys priorities, permutation_height_eq]
    exact (add_le_add_right (averageHeight_bound n hn) 1).trans_eq (add_comm _ _)

theorem expected_rank_search_work {n : ℕ} (hn : 0 < n) (keys : Fin n ↪o κ)
    (priorities : Fin n ↪o π) (query : κ) :
    expected (fun p : Equiv.Perm (Fin n) => ((search query (rankTreap keys priorities p)).2 : ℝ))
      ≤ 1 + 3 * Real.log (n+3) / Real.log 2 :=
  (expected_search_upper (rankTreap keys priorities) query).trans
    (expected_rank_height_bounds hn keys priorities).2

theorem expected_rank_insert_work {n : ℕ} (hn : 0 < n) (keys : Fin n ↪o κ)
    (priorities : Fin n ↪o π) (v : Entry κ π) :
    expected (fun p : Equiv.Perm (Fin n) =>
      ((insert v (rankTreap keys priorities p)).2.1 + (insert v (rankTreap keys priorities p)).2.2 : ℝ))
      ≤ 2 * (1 + 3 * Real.log (n+3) / Real.log 2) := by
  refine (expected_insert_upper (rankTreap keys priorities) v).trans ?_
  change CLRS.SearchTrees.RandomFubini.mean
    (fun p : Equiv.Perm (Fin n) => 2 * (height (rankTreap keys priorities p) : ℝ)) ≤ _
  rw [mean_scale]
  exact mul_le_mul_of_nonneg_left (expected_rank_height_bounds hn keys priorities).2 (by norm_num)

/-- The expected height for any ordered embeddings of the ranks, with the
underlying key and priority types allowed to vary with the table size. -/
noncomputable def rankHeightMean (n : ℕ) : ℝ :=
  expected (fun p : Equiv.Perm (Fin n) =>
    (height (rankTreap ((OrderIso.refl (Fin n)).toOrderEmbedding) ((OrderIso.refl (Fin n)).toOrderEmbedding) p) : ℝ))

theorem expected_rank_height_general {n : ℕ} (keys : Fin n ↪o κ) (priorities : Fin n ↪o π) :
    expected (fun p : Equiv.Perm (Fin n) => (height (rankTreap keys priorities p) : ℝ)) =
      rankHeightMean n := by
  simp_rw [rankHeightMean, rank_height]

theorem rankHeightMean_nonneg (n : ℕ) : 0 ≤ rankHeightMean n := by
  unfold rankHeightMean expected
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem expected_rank_height_theta :
    rankHeightMean =Θ[Filter.atTop] (fun n : ℕ => Real.log n) := by
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · refine Asymptotics.IsBigO.of_bound (7 / Real.log 2) ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    have a : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : 0 < n := by omega
    obtain ⟨_,upper⟩ := expected_rank_height_bounds hn'
      ((OrderIso.refl (Fin n)).toOrderEmbedding) ((OrderIso.refl (Fin n)).toOrderEmbedding)
    change rankHeightMean n ≤ _ at upper
    have b : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
    have c := Real.log_le_log (show (0:ℝ) < (n:ℝ)+3 by positivity)
      (show (n:ℝ)+3 ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at c
    norm_num at c
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rankHeightMean_nonneg n),
      abs_of_nonneg (Real.log_nonneg (by linarith))]
    refine upper.trans ?_
    have h1 := (one_le_div pos).mpr b
    have h2 := div_le_div_of_nonneg_right c pos.le
    linarith [show 3 * Real.log (n+3) / Real.log 2 =
        3 * (Real.log (n+3) / Real.log 2) by ring,
      show 2 * Real.log n / Real.log 2 = 2 * (Real.log n / Real.log 2) by ring,
      show 7 / Real.log 2 * Real.log n = 7 * (Real.log n / Real.log 2) by ring]
  · refine Asymptotics.IsBigO.of_bound (Real.log 2) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have a : (1:ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨lower,_⟩ := expected_rank_height_bounds ((by omega : 0 < n))
      ((OrderIso.refl (Fin n)).toOrderEmbedding) ((OrderIso.refl (Fin n)).toOrderEmbedding)
    change _ ≤ rankHeightMean n at lower
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg a),
      abs_of_nonneg (rankHeightMean_nonneg n)]
    exact (Real.log_le_log (by positivity : (0:ℝ) < n) (by linarith : (n:ℝ) ≤ n+1)).trans
      (by simpa only [mul_comm (Real.log 2)] using (div_le_iff₀ pos).mp lower)


end CLRS.RedBlack.Treap
