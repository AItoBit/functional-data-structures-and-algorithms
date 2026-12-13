import GettingStarted.Merge
import OrderStats.SmallSelect

/-! # Problem 9-1. The largest i records in decreasing order -/
namespace CLRS.OrderStats.Largest
open CLRS.GettingStarted
variable {α : Type*} [LinearOrder α]

def descending (xs : List α) : List α := @msort (OrderDual α) _ xs

theorem descending_perm (xs : List α) : (descending xs).Perm xs :=
  @msort_perm (OrderDual α) _ xs

theorem descending_sorted (xs : List α) : (descending xs).Pairwise (· ≥ ·) :=
  @msort_sorted (OrderDual α) _ xs

/-- Sorting first allows taking the prefix. -/
def sortThenTake (xs : List α) (i : ℕ) := (descending xs).take i

def sortWork (xs : List α) (i : ℕ) :=
  @Cmsort (OrderDual α) _ xs + min xs.length i

theorem sortWork_bounds (xs : List α) (i : ℕ) :
    xs.length * Nat.log 2 xs.length ≤ 3*sortWork xs i ∧
    sortWork xs i ≤ xs.length * Nat.clog 2 xs.length + i := by
  have a := @Cmsort_ge_log (OrderDual α) _ xs
  have b := @Cmsort_le_clog (OrderDual α) _ xs
  unfold sortWork
  omega

/-- Select the threshold, partition, and sort just the retained records.
Stable choice inside the equal-key block makes their number exactly i. -/
def selectThenSort (xs : List α) (i : ℕ) : Option (List α) :=
  if i = 0 then some [] else
    ((@Small.ordinaryCut (OrderDual α) _ α id) xs i).map
      (fun c => descending (c.low ++ [c.pivot]))

theorem ordered_join {a b : List α} {xs : List α}
    (h : (a ++ b).Perm xs) (cross : ∀ x ∈ a, ∀ y ∈ b, y ≤ x) :
    descending a ++ descending b = descending xs := by
  change @msort (OrderDual α) _ a ++ @msort (OrderDual α) _ b = @msort (OrderDual α) _ xs
  apply List.eq_of_perm_of_sorted (r := (@LE.le (OrderDual α) _))
  · exact (((descending_perm a).append (descending_perm b)).trans h).trans (descending_perm xs).symm
  · apply List.pairwise_append.mpr
    exact ⟨descending_sorted a,descending_sorted b,fun x hx y hy =>
      cross x ((descending_perm a).mem_iff.mp hx) y ((descending_perm b).mem_iff.mp hy)⟩
  · exact descending_sorted xs

theorem selectThenSort_correct (xs : List α) {i : ℕ} (h : i ≤ xs.length) :
    selectThenSort xs i = some (sortThenTake xs i) := by
  by_cases hi : i = 0
  · simp [selectThenSort,hi,sortThenTake]
  · have hp : 0 < i := by omega
    obtain ⟨c,e,valid⟩ := @Small.ordinary_valid (OrderDual α) _ α id xs i hp h
    have H := ordered_join (a:=c.low ++ [c.pivot]) (b:=c.high)
      (by simpa [Small.Cut.join,List.append_assoc] using valid.perm)
      (fun x hx y hy => by
        rcases List.mem_append.mp hx with hx|hx
        · exact (show y ≤ c.pivot from valid.high_ge y hy).trans (show c.pivot ≤ x from valid.low_le x hx)
        · simp at hx; subst x; exact valid.high_ge y hy)
    have E : (descending (c.low ++ [c.pivot])).length = i := by
      rw [(descending_perm _).length_eq,List.length_append,List.length_singleton]
      exact valid.rank
    unfold selectThenSort sortThenTake
    rw [if_neg hi,e,← H,← E,List.take_left]
    rfl

/-- Comparison budget after the initial partition. The first term
bounds the actual median-of-medians and partition passes. -/
def selectWork (xs : List α) (i : ℕ) : ℕ :=
  if i = 0 then 0 else
    Small.linearCutCost xs.length +
      match (@Small.ordinaryCut (OrderDual α) _ α id) xs i with
      | none => 0
      | some c => @Cmsort (OrderDual α) _ (c.low ++ [c.pivot])

theorem selectWork_bound (xs : List α) {i : ℕ} (h : i ≤ xs.length) :
    selectWork xs i ≤ 203*xs.length + i*Nat.clog 2 i := by
  by_cases hi : i = 0
  · simp [selectWork,hi]
  · have hp : 0 < i := by omega
    obtain ⟨c,e,valid⟩ := @Small.ordinary_valid (OrderDual α) _ α id xs i hp h
    have E : (c.low ++ [c.pivot]).length = i := by
      rw [List.length_append,List.length_singleton]
      exact valid.rank
    rw [selectWork,if_neg hi,e]
    have C := @Cmsort_le_clog (OrderDual α) _ (c.low ++ [c.pivot])
    rw [E] at C
    simpa [Small.linearCutCost] using Nat.add_le_add_left C (203*xs.length)

theorem selectWork_lower (xs : List α) {i : ℕ} (hi : 0 < i) (h : i ≤ xs.length) :
    609*xs.length + i*Nat.log 2 i ≤ 3*selectWork xs i := by
  obtain ⟨c,e,valid⟩ := @Small.ordinary_valid (OrderDual α) _ α id xs i hi h
  have E : (c.low ++ [c.pivot]).length = i := by
    rw [List.length_append,List.length_singleton]
    exact valid.rank
  rw [selectWork,if_neg hi.ne',e]
  have C := @Cmsort_ge_log (OrderDual α) _ (c.low ++ [c.pivot])
  rw [E] at C
  simp only [Small.linearCutCost]
  omega

end CLRS.OrderStats.Largest
