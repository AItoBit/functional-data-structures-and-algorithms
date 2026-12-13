import ComputationalGeometry.ClosestFast

namespace CLRS.ComputationalGeometry.Closest

variable {α V : Type} [LinearOrder V]

theorem minimum_has_some_left (cost : α → V) (x : α) (y : Option α) :
    (minimum cost (some x) y).isSome = true := by
  cases y with
  | none => rfl
  | some z =>
    change (if cost x ≤ cost z then some x else some z).isSome = true
    split <;> rfl

theorem select_has_some (cost : α → V) (x : α) (y : List α) :
    (select cost (x::y)).isSome = true := minimum_has_some_left _ _ _

theorem pairs_nonempty_of_length {α : Type} (x : List α) (h : 2 ≤ x.length) :
    pairs x ≠ [] := by
  cases x with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b ys => simp [pairs]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem divideFast_some (xs : List (Point K)) (h : 2 ≤ xs.length) :
    (divideFast xs).pair.isSome = true := by
  rw [divideFast]
  split
  · have ne := pairs_nonempty_of_length xs h
    cases hp : pairs xs with
    | nil => exact False.elim (ne hp)
    | cons x ys => exact select_has_some _ _ _
  · rename_i h'
    let l := xs.take ((xs.length+1)/2)
    let r := xs.drop ((xs.length+1)/2)
    have ll : 2 ≤ l.length := by dsimp [l]; rw [List.length_take]; omega
    have llt : l.length < xs.length := by dsimp [l]; rw [List.length_take]; omega
    have SOME := divideFast_some l ll
    cases lb : (divideFast l).pair with
    | none => simp [lb] at SOME
    | some a =>
      have mb := minimum_has_some_left euclidean.cost a (divideFast r).pair
      change (combineSeven _ (minimum euclidean.cost (divideFast l).pair (divideFast r).pair) _ _).isSome = true
      rw [lb]
      cases m : minimum euclidean.cost (some a) (divideFast r).pair with
      | none => simp [m] at mb
      | some v => exact minimum_has_some_left _ _ _
termination_by xs.length
decreasing_by exact llt

/-- Count a comparison between two distances for each candidate and each
merge of incumbent answers. The comparison operation reads already available
point coordinates, in the same arithmetic model as the chapter. -/
def measuredComparisons (xs : List (Point K)) : ℕ :=
  if _ : xs.length ≤ 3 then (pairs xs).length
  else
    let k := (xs.length+1)/2
    let l := xs.take k
    let r := xs.drop k
    let A := divideFast l
    let B := divideFast r
    let best := minimum euclidean.cost A.pair B.pair
    let localCount := match best with
      | none => (pairs (A.byY++B.byY)).length
      | some c => (candidatesSeven (medianCut xs k) (euclidean.cost c) A.byY B.byY).length+2
    measuredComparisons l+measuredComparisons r+localCount
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem few_pairs {α : Type} (xs : List α) (h : xs.length ≤ 3) : (pairs xs).length ≤ xs.length := by
  cases xs with
  | nil => simp [pairs]
  | cons a xs =>
    cases xs with
    | nil => simp [pairs]
    | cons b xs =>
      cases xs with
      | nil => simp [pairs]
      | cons c xs =>
        cases xs with
        | nil => simp [pairs]
        | cons d xs => simp at h

theorem measuredComparisons_le {xs : List (Point K)} (sx : xs.Pairwise (fun a b => a.1≤b.1))
    (root : ∀ v : Candidate K, ∃ d : K, 0 ≤ d ∧ euclidean.cost v = d^2) :
    measuredComparisons xs ≤ comparisonBudget xs.length := by
  rw [measuredComparisons,comparisonBudget]
  split
  · rename_i h
    exact few_pairs _ h
  · rename_i h
    let k := (xs.length+1)/2
    let l := xs.take k
    let r := xs.drop k
    let A := divideFast l
    let B := divideFast r
    have ll : l.length = k := by dsimp [l]; rw [List.length_take]; dsimp [k]; omega
    have rr : r.length = xs.length/2 := by dsimp [r,k]; rw [List.length_drop]; omega
    have a := (divideFast_correct l (sx.take (i:=k)) root).1.length_eq
    have b := (divideFast_correct r (sx.drop (i:=k)) root).1.length_eq
    have first := measuredComparisons_le (xs:=l) (sx.take (i:=k)) root
    have second := measuredComparisons_le (xs:=r) (sx.drop (i:=k)) root
    rw [ll] at first
    rw [rr] at second
    have someA : A.pair.isSome = true := divideFast_some l (by rw [ll]; dsimp [k]; omega)
    cases al : A.pair with
    | none => simp [al] at someA
    | some p =>
      have best := minimum_has_some_left euclidean.cost p B.pair
      cases eq : minimum euclidean.cost A.pair B.pair with
      | none =>
        rw [← al,eq] at best
        contradiction
      | some c =>
        have cb := candidatesSeven_count (medianCut xs k) (euclidean.cost c) A.byY B.byY
        change A.byY.length=l.length at a
        change B.byY.length=r.length at b
        rw [a,b,ll,rr] at cb
        change measuredComparisons l+measuredComparisons r+
          (match minimum euclidean.cost A.pair B.pair with
          | none => _
          | some c => _) ≤ _
        rw [eq]
        change measuredComparisons l+measuredComparisons r+((candidatesSeven (medianCut xs k) (euclidean.cost c) A.byY B.byY).length+2) ≤ _
        dsimp only [k] at first cb ⊢
        omega
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

end CLRS.ComputationalGeometry.Closest
