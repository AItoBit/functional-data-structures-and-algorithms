import Quick.RatesCore
import Quick.CoreSort
import Quick.MedianLimit

namespace CLRS.Quick.Median
variable {α β : Type*} [LinearOrder α]

/-- At most three comparisons select the middle key. The inputs may be
positions, so the procedure returns an index even when keys tie. -/
def medianOf (key : β → α) (a b c : β) : β :=
  if key a ≤ key b then
    if key b ≤ key c then b else if key a ≤ key c then c else a
  else
    if key a ≤ key c then a else if key b ≤ key c then c else b

theorem medianOf_member (key : β → α) (a b c : β) :
    medianOf key a b c = a ∨ medianOf key a b c = b ∨ medianOf key a b c = c := by
  unfold medianOf
  split_ifs <;> simp

theorem medianOf_middle (key : β → α) (a b c : β) (ab : key a ≤ key b)
    (bc : key b ≤ key c) : medianOf key a b c = b := by simp [medianOf,ab,bc]

/-- Convert a choice of three distinct offsets into a quicksort strategy.
For intervals smaller than three, use the last pivot. -/
def strategy (samples : (p r : ℕ) → Core.Arr α → Option (Triple (r+1-p))) :
    Core.Strategy (α:=α) := fun p r A =>
  match samples p r A with
  | none => r-p
  | some t => (medianOf (fun i : Fin (r+1-p) => A (p+i.val))
    (lower t) (median t) (upper t)).val

theorem strategy_rank (A : Core.Arr α) (p r : ℕ)
    (h : Core.SortedOn p r A) (t : Triple (r+1-p)) :
    medianOf (fun i : Fin (r+1-p) => A (p+i.val)) (lower t) (median t) (upper t) =
      median t := by
  obtain ⟨hl,hu⟩ := ordered t
  change (lower t).val < (median t).val at hl
  change (median t).val < (upper t).val at hu
  have b := (upper t).isLt
  exact medianOf_middle _ _ _ _ (h _ _ (by omega) (by omega) (by omega))
    (h _ _ (by omega) (by omega) (by omega))

theorem endpoint_low {n : ℕ} (h : 0 < n) :
    prob (⟨0,h⟩ : Fin n) = 0 := by simp [exact_prob,weight]

theorem endpoint_high (n : ℕ) : prob (Fin.last n) = 0 := by
  have h : ((n+1:ℕ):ℝ)-1-(n:ℝ) = 0 := by push_cast; ring
  simp only [exact_prob,weight,Fin.val_last,h,mul_zero,zero_div]

 /-- Problem 7-5(d). Every choice of the sampled triple obeys the same
partition-tree lower bound, even before the pivot-selection comparisons. -/
theorem median_sort_lower (samples : (p r : ℕ) → Core.Arr α → Option (Triple (r+1-p)))
    (p r : ℕ) (A : Core.Arr α) (hp : 0 < p) (hn : 64 ≤ r+1-p) :
    (↑(r+1-p):ℝ)*Real.log ↑(r+1-p) ≤
      2*Real.log 2*↑(Core.quick (strategy samples) p r A).2.2 :=
  Rates.best_run (strategy samples) p r A hp hn

theorem exact_formula {n : ℕ} (j : Fin n) :
    prob j = 6 * (j.val:ℝ) * (n-1-j.val) / ((n:ℝ)*(n-1)*(n-2)) := by
  rw [exact_prob, weight, total, div_div_eq_mul_div]
  ring

end CLRS.Quick.Median
