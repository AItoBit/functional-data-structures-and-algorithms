import ComputationalGeometry.ClosestMerge
import Mathlib.Data.Nat.Log

namespace CLRS.ComputationalGeometry.Closest

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Result (K : Type) where
  byY : List (Point K)
  pair : Option (Candidate K)

def divideFast (xs : List (Point K)) : Result K :=
  if _ : xs.length ≤ 3 then ⟨xs.mergeSort yOrder,select euclidean.cost (pairs xs)⟩
  else
    let k := (xs.length+1)/2
    let A := divideFast (xs.take k)
    let B := divideFast (xs.drop k)
    let best := minimum euclidean.cost A.pair B.pair
    let ys := (mergedTags A.byY B.byY).map Prod.snd
    ⟨ys,combineSeven (medianCut xs k) best A.byY B.byY⟩
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem ySorted (xs : List (Point K)) :
    (xs.mergeSort yOrder).Pairwise (fun a b => a.2 ≤ b.2) := by
  simpa only [yOrder,decide_eq_true_eq] using
    (List.sorted_mergeSort (le:=fun (a b : Point K) => yOrder a b)
      (fun a b c ab bc => decide_eq_true (of_decide_eq_true ab |>.trans (of_decide_eq_true bc)))
      (fun a b => by simpa [yOrder] using le_total a.2 b.2) xs)

def FastCorrect (xs : List (Point K)) (res : Result K) : Prop :=
  res.byY.Perm xs ∧ res.byY.Pairwise (fun a b => a.2≤b.2) ∧
    Selects euclidean.cost res.pair (UnorderedIn xs)

theorem divideFast_correct (xs : List (Point K)) (sx : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (root : ∀ v : Candidate K, ∃ d : K, 0 ≤ d ∧ euclidean.cost v = d^2) :
    FastCorrect xs (divideFast xs) := by
  rw [divideFast]
  split
  · exact ⟨List.mergeSort_perm _ _,ySorted xs,selects_unordered euclidean_symmetric (select_correct _ _)⟩
  · rename_i h
    let k := (xs.length+1)/2
    let l := xs.take k
    let r := xs.drop k
    let A := divideFast l
    let B := divideFast r
    have kl : k < xs.length := by dsimp [k]; omega
    obtain ⟨ap,ay,ac⟩ := divideFast_correct l (sx.take (i:=k)) root
    obtain ⟨bp,byy,bc⟩ := divideFast_correct r (sx.drop (i:=k)) root
    change A.byY.Perm l at ap
    change B.byY.Perm r at bp
    have perm : (A.byY++B.byY).Perm xs :=
      (List.take_append_drop k xs) ▸ ap.append bp
    have ca : Selects euclidean.cost A.pair (UnorderedIn A.byY) :=
      ⟨fun c h => (unordered_perm ap c).mpr (ac.1 c h),
        fun c h => ac.2 c ((unordered_perm ap c).mp h)⟩
    have cb : Selects euclidean.cost B.pair (UnorderedIn B.byY) :=
      ⟨fun c h => (unordered_perm bp c).mpr (bc.1 c h),
        fun c h => bc.2 c ((unordered_perm bp c).mp h)⟩
    have sides := cut_bounds kl sx
    have combined := combineSeven_correct (medianCut xs k) A.byY B.byY _ (minimum_selects _ ca cb)
      (fun a ha => sides.1 a (ap.mem_iff.mp ha)) (fun b hb => sides.2 b (bp.mem_iff.mp hb)) ay byy root
    refine ⟨(mergedTags_points A.byY B.byY).trans perm,
      List.pairwise_map.mpr (mergedTags_sorted ay byy),?_⟩
    exact ⟨fun c h => (unordered_perm perm c).mp (combined.1 c h),
      fun c h => combined.2 c ((unordered_perm perm c).mpr h)⟩
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem real_roots (v : Candidate ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ euclidean.cost v = d^2 :=
  let n : 0 ≤ euclidean.cost v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  ⟨Real.sqrt (euclidean.cost v),Real.sqrt_nonneg _,(Real.sq_sqrt n).symm⟩

/-- Only sort x once. All y-ordering after the at-most-three-point leaves
uses merging. The implementation uses squared distances throughout. -/
def runFast (xs : List (Point K)) : Option (Candidate K) :=
  (divideFast (sortX xs)).pair

theorem runFast_correct (xs : List (Point ℝ)) :
    Selects euclidean.cost (runFast xs) (UnorderedIn xs) := by
  have P : (sortX xs).Perm xs := List.mergeSort_perm _ _
  have g := (divideFast_correct (sortX xs) (sortX_ordered xs) real_roots).2.2
  exact ⟨fun a h => (unordered_perm P a).mp (g.1 a h),
    fun a h => g.2 a ((unordered_perm P a).mpr h)⟩

/-- Budget for distance evaluations in the recursion. The non-base-node
charge is seven candidates per input point plus two comparisons with
incumbents. This is separate from the cost of the initial x-sort. -/
def comparisonBudget (n : ℕ) : ℕ :=
  if _ : n≤3 then n else
    comparisonBudget ((n+1)/2) + comparisonBudget (n/2) + 9*n
termination_by n
decreasing_by all_goals omega

theorem comparisonBudget_pow (n k : ℕ) (h : n ≤ 2^k) :
    comparisonBudget n ≤ (9*k+1)*n := by
  induction k generalizing n with
  | zero =>
    have small : n≤3 := by simpa using h.trans (by decide : 2^0 ≤ 3)
    rw [comparisonBudget]
    simp [small]
  | succ k ih =>
    rw [comparisonBudget]
    split
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · rw [pow_succ 2 k] at h
      have hl := ih ((n+1)/2) (by omega)
      have hr := ih (n/2) (by omega)
      have add := Nat.add_le_add hl hr
      rw [← Nat.mul_add,show (n+1)/2+n/2 = n by omega] at add
      convert Nat.add_le_add_right add (9*n) using 1
      ring

theorem comparisonBudget_bound (n : ℕ) :
    comparisonBudget n ≤ (9*Nat.clog 2 n+1)*n :=
  comparisonBudget_pow n _ (Nat.le_pow_clog (by decide) _)

end CLRS.ComputationalGeometry.Closest
