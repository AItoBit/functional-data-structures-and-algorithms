import Linear.AverageLanes
import GettingStarted.Merge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Flatten

/-! # Sorting the lanes and merging them
The merge and comparison counters are reused from Chapter 2. -/
namespace CLRS.Linear.Average
open Finset CLRS.GettingStarted
variable {α : Type*} [LinearOrder α]

def streams {n k : ℕ} (hk : 0 < k) (A : Fin n → α) : List (List α) :=
  List.ofFn (fun r : Fin k => List.ofFn (lane hk A r))

omit [LinearOrder α] in
theorem count_ofFn {n : ℕ} (p : α → Bool) (f : Fin n → α) :
    (List.ofFn f).countP p = ∑ i, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ,ih]
    simp [Nat.add_comm]

theorem streams_perm {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    (streams hk A).flatten.Perm (List.ofFn A) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [streams,List.count_eq_countP,List.countP_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,count_ofFn]
  unfold lane
  rw [← Fintype.sum_sigma (fun j => if A ((lanes n k hk).symm j) == x then (1:ℕ) else 0)]
  exact ((lanes n k hk).symm.sum_comp (fun i => if A i == x then (1:ℕ) else 0))

theorem streams_sorted {n k : ℕ} [Inhabited α] (hk : 0 < k) (A : Fin n → α)
    (h : KSorted (indexed A) n k) :
    ∀ l ∈ streams hk A, l.Pairwise (· ≤ ·) := by
  intro l hl
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hl
  exact List.pairwise_ofFn.mpr (fun _ _ hlt => ((stride_iff hk A).mp h r) hlt.le)

def finish {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :=
  mergeAll (streams hk A)

theorem finish_correct {n k : ℕ} [Inhabited α] (hk : 0 < k) (A : Fin n → α)
    (h : KSorted (indexed A) n k) :
    (finish hk A).Pairwise (· ≤ ·) ∧ (finish hk A).Perm (List.ofFn A) := by
  exact ⟨mergeAll_sorted _ (streams_sorted hk A h),
    (mergeAll_perm _).trans (streams_perm hk A)⟩

theorem finish_cost {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    CmergeAll (streams hk A) ≤ n * Nat.clog 2 k := by
  have E := (streams_perm hk A).length_eq
  simp only [List.length_ofFn] at E
  have h := CmergeAll_le (streams hk A)
  rw [E] at h
  simpa only [streams,List.length_ofFn,ceilLog2] using h

theorem laneLength_bound {n k : ℕ} (r : Fin k) :
    laneLength n k r.val ≤ (n+k-1)/k :=
  Nat.div_le_div_right (Nat.sub_le _ _)

def laneCost {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :=
  ∑ r : Fin k, Cmsort (List.ofFn (lane hk A r))

theorem length_sum (n k : ℕ) (hk : 0 < k) :
    (∑ r : Fin k, laneLength n k r.val) = n := by
  have h := Fintype.card_congr (lanes n k hk)
  rw [Fintype.card_fin,Fintype.card_sigma] at h
  simpa using h.symm

theorem laneCost_bound {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    laneCost hk A ≤ n * Nat.clog 2 ((n+k-1)/k) := by
  unfold laneCost
  conv_rhs => lhs; rw [← length_sum n k hk]
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  refine (Cmsort_le_clog _).trans ?_
  simp only [List.length_ofFn]
  exact Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (laneLength_bound r))

/-- The measured merge sort of a lane equals the lane sorted by its
canonical tuple permutation, because both are ordered permutations. -/
theorem lane_eq_merge {n k : ℕ} (hk : 0 < k) (A : Fin n → α) (r : Fin k) :
    List.ofFn (lane hk (sortLanes hk A) r) = msort (List.ofFn (lane hk A r)) := by
  have E : lane hk (sortLanes hk A) r = lane hk A r ∘ Tuple.sort (lane hk A r) := by
    funext j
    simp only [lane,sortLanes,move,Function.comp_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply,Equiv.sigmaCongrRight_apply]
  apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
  · rw [E]
    exact (Equiv.Perm.ofFn_comp_perm _ _).trans (msort_perm _).symm
  · exact List.pairwise_ofFn.mpr (fun _ _ h => lane_sorted hk A r h.le)
  · exact msort_sorted _

end CLRS.Linear.Average

namespace CLRS.Linear.Average
open CLRS.GettingStarted
variable {α : Type*} [LinearOrder α]

/-- Independently sort all residue classes using merge sort, then scatter
them back to their original strides. -/
def scatter {n k : ℕ} (hk : 0 < k) (A : Fin n → α) (i : Fin n) : α :=
  let loc := lanes n k hk i
  let sorted := msort (List.ofFn (lane hk A loc.1))
  sorted[loc.2.val]'(by
    simp only [sorted,msort_length,List.length_ofFn]
    exact loc.2.isLt)

theorem scatter_eq {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    scatter hk A = sortLanes hk A := by
  funext i
  unfold scatter
  let loc := lanes n k hk i
  have E := lane_eq_merge hk A loc.1
  have F : (msort (List.ofFn (lane hk A loc.1))).get ⟨loc.2.val,by simp⟩ =
      lane hk (sortLanes hk A) loc.1 loc.2 := by
    have H := congrArg (fun l : List α => l[loc.2.val]?) E
    dsimp only at H
    rw [List.getElem?_eq_getElem (l := List.ofFn (lane hk (sortLanes hk A) loc.1)) (by simp),List.getElem?_eq_getElem (l := msort (List.ofFn (lane hk A loc.1))) (by simp),
      List.getElem_ofFn] at H
    exact (Option.some.inj H).symm
  change (msort (List.ofFn (lane hk A loc.1))).get ⟨loc.2.val,_⟩ = sortLanes hk A i
  rw [F]
  simp only [lane]
  have e : (lanes n k hk).symm loc = i := (lanes n k hk).symm_apply_apply i
  exact congrArg (sortLanes hk A) e

theorem scatter_correct [Inhabited α] {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    KSorted (indexed (scatter hk A)) n k ∧ (List.ofFn (scatter hk A)).Perm (List.ofFn A) := by
  rw [scatter_eq]
  exact sortLanes_correct hk A

end CLRS.Linear.Average

namespace CLRS.Linear.Average
open CLRS.GettingStarted
variable {α : Type*} [LinearOrder α] [Inhabited α]

/-- Materialize each sorted lane once and scatter using indexed array
reads. The proof relates this execution to the permutation model. -/
def scatterArray {n k : ℕ} (hk : 0 < k) (A : Fin n → α) : Array α :=
  let sorted := Array.ofFn (fun r : Fin k => (msort (List.ofFn (lane hk A r))).toArray)
  Array.ofFn fun i : Fin n =>
    let loc := lanes n k hk i
    (sorted[loc.1.val]!).getD loc.2.val default

theorem scatterArray_eq {n k : ℕ} (hk : 0 < k) (A : Fin n → α) :
    (scatterArray hk A).toList = List.ofFn (scatter hk A) := by
  unfold scatterArray
  rw [Array.toList_ofFn]
  congr 1
  funext i
  simp only [scatter, getElem!_pos,Array.size_ofFn,Fin.isLt, Array.getElem_ofFn]
  simp [Array.getD,List.getElem?_toArray,List.getElem?_eq_getElem]

end CLRS.Linear.Average
