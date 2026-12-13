import DynamicProgramming.BitonicTour
import Mathlib.Data.Real.Sqrt

namespace CLRS.DynamicProgramming.Bitonic

abbrev Point := ℝ × ℝ

noncomputable def ordered (pts : List Point) : List Point :=
  pts.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem ordered_perm (pts : List Point) : (ordered pts).Perm pts :=
  List.mergeSort_perm _ _

theorem ordered_strict (pts : List Point) (h : (pts.map Prod.fst).Nodup) :
    (ordered pts).Pairwise (fun a b => a.1 < b.1) := by
  have nd := ((ordered_perm pts).map Prod.fst).nodup_iff.mpr h
  have ordered_le : (ordered pts).Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [ordered] using List.sorted_mergeSort
      (le := fun (a b : Point) => decide (a.1 ≤ b.1))
      (fun a b c ab bc => decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
      (fun a b => by simpa using le_total a.1 b.1) pts
  have both := List.pairwise_and_iff.mpr ⟨ordered_le, List.pairwise_map.mp nd⟩
  exact both.imp (fun ⟨le,ne⟩ => lt_of_le_of_ne le ne)

/-- Array reads and the exact real distance oracle are constant-time
primitives in the real-RAM work model of this problem. -/
noncomputable def distance (pts : Array Point) (i j : ℕ) : ℝ :=
  let a := pts[i]?.getD (0,0)
  let b := pts[j]?.getD (0,0)
  Real.sqrt ((a.1-b.1)^2+(a.2-b.2)^2)

structure GeometricResult where
  left : List ℕ
  right : List ℕ
  sortedPoints : Array Point
  total : ℝ

noncomputable def euclidean (pts : List Point) : Option GeometricResult :=
  let a := (ordered pts).toArray
  if pts.length < 2 then none
  else (solve (distance a) (pts.length-2)).map fun c =>
    let (l,r) := arms c.plan
    ⟨l,r,a,c.score⟩

theorem euclidean_optimal (pts : List Point) (h : 2 ≤ pts.length) :
    ∃ r, euclidean pts = some r ∧ r.sortedPoints.toList.Perm pts ∧
      Tour (pts.length-1) r.left r.right ∧
      r.total = tourWeight (distance r.sortedPoints) (pts.length-1) r.left r.right ∧
      ∀ a b, Tour (pts.length-1) a b →
        r.total ≤ tourWeight (distance r.sortedPoints) (pts.length-1) a b := by
  let d := distance (ordered pts).toArray
  have e : pts.length-2+1 = pts.length-1 := by omega
  obtain ⟨c,hc,valid,score,least⟩ := tour_optimal d (pts.length-2)
  rw [e] at valid score least
  refine ⟨⟨(arms c.plan).1,(arms c.plan).2,(ordered pts).toArray,c.score⟩, ?_,
    by simpa using ordered_perm pts, valid, score, least⟩
  simp [euclidean, Nat.not_lt_of_ge h, show solve (distance (ordered pts).toArray) (pts.length - 2) = some c from hc]

end CLRS.DynamicProgramming.Bitonic
