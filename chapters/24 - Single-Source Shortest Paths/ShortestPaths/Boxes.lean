import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Coordinate permutations are compared by their sorted normal forms.
The formulation allows repeated dimensions and arbitrary exact ordered coordinates. -/
namespace CLRS.ShortestPaths.Boxes

def canonical [LinearOrder α] (xs : List α) : List α :=
  xs.mergeSort (fun a b => decide (a ≤ b))

def Nests [LT α] (xs ys : List α) : Prop :=
  ∃ zs, zs.Perm xs ∧ List.Forall₂ (· < ·) zs ys

theorem canonical_perm [LinearOrder α] (xs : List α) : (canonical xs).Perm xs :=
  List.mergeSort_perm _ _

theorem canonical_sorted [LinearOrder α] (xs : List α) : (canonical xs).Pairwise (· ≤ ·) :=
  List.sorted_mergeSort' _ _

private def countLT [LinearOrder α] (x : α) (xs : List α) :=
  xs.countP (fun y => decide (y < x))
private def countLE [LinearOrder α] (x : α) (xs : List α) :=
  xs.countP (fun y => decide (y ≤ x))

private theorem count_bound [LinearOrder α] {xs ys : List α}
    (h : List.Forall₂ (· < ·) xs ys) (x : α) : countLE x ys ≤ countLT x xs := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons a b xs ys ab h ih =>
    unfold countLE countLT at *
    rw [List.countP_cons,List.countP_cons]
    by_cases bx : b ≤ x
    · have ax : a < x := ab.trans_le bx
      simp [bx,ax,ih]
    · simp [bx]
      omega

private theorem matching_of_counts [LinearOrder α] {xs ys : List α}
    (sx : xs.Pairwise (· ≤ ·)) (sy : ys.Pairwise (· ≤ ·))
    (lengths : xs.length = ys.length) (counts : ∀ x, countLE x ys ≤ countLT x xs) :
    List.Forall₂ (· < ·) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => simp at lengths
  | cons a xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons b ys =>
      have ab : a < b := by
        by_contra! h
        have zero : countLT b (a::xs) = 0 := by
          apply List.countP_eq_zero.mpr
          intro y hy yh
          have lt := of_decide_eq_true yh
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (not_lt_of_ge h) lt
          · exact (not_lt_of_ge (h.trans ((List.pairwise_cons.mp sx).1 _ hy))) lt
        have pos : 0 < countLE b (b::ys) := List.countP_pos_iff.mpr ⟨b,by simp,by simp⟩
        have bound := counts b
        rw [zero] at bound
        omega
      refine .cons ab (ih sx.tail sy.tail (by simpa using lengths) ?_)
      intro t
      by_cases bt : b ≤ t
      · have at' := ab.trans_le bt
        have bound := counts t
        unfold countLE countLT at *
        rw [List.countP_cons_of_pos (by simp [bt]),List.countP_cons_of_pos (by simp [at'])] at bound
        omega
      · have zero : countLE t ys = 0 := by
          apply List.countP_eq_zero.mpr
          intro y hy hit
          exact bt (((List.pairwise_cons.mp sy).1 _ hy).trans (of_decide_eq_true hit))
        rw [zero]
        exact Nat.zero_le _

/-- Sorting both coordinate lists gives a necessary and sufficient test. -/
theorem nests_iff_canonical [LinearOrder α] (xs ys : List α) :
    Nests xs ys ↔ List.Forall₂ (· < ·) (canonical xs) (canonical ys) := by
  constructor
  · intro ⟨zs, perm, matching⟩
    refine matching_of_counts (canonical_sorted xs) (canonical_sorted ys) ?_ ?_
    · exact (canonical_perm xs).length_eq.trans
        (perm.length_eq.symm.trans (matching.length_eq.trans (canonical_perm ys).length_eq.symm))
    · intro x
      unfold countLE countLT
      rw [(canonical_perm ys).countP_eq, (canonical_perm xs).countP_eq, ← perm.countP_eq]
      exact count_bound matching x
  · intro matching
    obtain ⟨zs, h, perm⟩ := List.perm_comp_forall₂ (canonical_perm ys).symm matching.flip
    exact ⟨zs, perm.trans (canonical_perm xs), h.flip⟩

theorem nests_trans [LinearOrder α] {xs ys zs : List α} (h : Nests xs ys) (k : Nests ys zs) :
    Nests xs zs := by
  have a := (nests_iff_canonical _ _).mp h
  have b := (nests_iff_canonical _ _).mp k
  apply (nests_iff_canonical _ _).mpr
  rw [List.forall₂_iff_get] at *
  exact ⟨a.1.trans b.1,fun i hl hr =>
    let hm : i < (canonical ys).length := by simpa [← a.1] using hl
    (a.2 i hl hm).trans (b.2 i hm hr)⟩

def compareSorted [LinearOrder α] (xs ys : List α) : Bool :=
  if xs.length = ys.length then (xs.zip ys).all (fun (a,b) => decide (a < b)) else false

def canNest [LinearOrder α] (xs ys : List α) : Bool :=
  compareSorted (canonical xs) (canonical ys)

theorem compareSorted_spec [LinearOrder α] (xs ys : List α) :
    compareSorted xs ys = true ↔ List.Forall₂ (· < ·) xs ys := by
  unfold compareSorted
  rw [List.forall₂_iff_zip]
  by_cases h : xs.length = ys.length
  · simp [h,List.all_eq_true,Prod.forall]
  · simp [h]

theorem canNest_spec [LinearOrder α] (xs ys : List α) : canNest xs ys = true ↔ Nests xs ys := by
  rw [canNest, compareSorted_spec, nests_iff_canonical]

end CLRS.ShortestPaths.Boxes
