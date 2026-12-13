import OrderStats.WeightedSelect
import OrderStats.DetCost

/-! # The linear-time weighted median and its application -/
namespace CLRS.OrderStats.Weighted
variable {α β : Type*} [LinearOrder β]

/-- Pick the upper central rank of the coordinates with the verified
groups-of-five selector. Strict sides are both at most half the input. -/
def pivotFive : Pivot β := fun xs => Det.run 5 xs (xs.length/2)

theorem pivot_five_balanced : Balanced (pivotFive : Pivot β) := by
  intro xs h
  have hp := List.length_pos_iff.mpr h
  obtain ⟨⟨x,hx,hr⟩,_⟩ := Det.select_five xs (i:=xs.length/2) (by omega)
  have he := Det.countLT_eq x xs
  have hu := Det.split_length x xs
  have l := hr.1
  have r := hr.2
  rw [he] at l
  exact ⟨x,Det.rank_mem hr,hx,l,by change (Det.high x xs).length ≤ xs.length/2; omega⟩

theorem pivot_five_work (xs : List β) : (pivotFive xs).2 ≤ 200 * xs.length :=
  Det.run_linear 5 (Or.inl rfl) xs (xs.length/2)

/-- The weighted lower median using the chapter's linear pivot routine. -/
noncomputable def select (key : α → β) (w : α → ℝ) (xs : List α) :=
  linearMedian pivotFive key w xs

theorem select_correct (key : α → β) (w : α → ℝ) (xs : List α)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hm : 0 < mass w xs) :
    ∃ a ∈ xs, (select key w xs).1 = some (key a) ∧ LowerMedian key w xs (key a) :=
  linear_median_correct pivotFive pivot_five_balanced key w xs hw hm

/-- Part (c). The algorithm always reads all n weights. The geometric
budget is linear because it recurses into only one strict side. -/
theorem select_work (key : α → β) (w : α → ℝ) (xs : List α) :
    xs.length ≤ (select key w xs).2 ∧ (select key w xs).2 ≤ 403*xs.length :=
  linear_median_work pivotFive pivot_five_balanced 200 pivot_five_work key w xs

theorem sorted_and_linear_agree (key : α → β) (w : α → ℝ) (xs : List α)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hm : 0 < mass w xs) :
    (sortedMedian key w xs).map key = (select key w xs).1 := by
  obtain ⟨a,_,ha,hx⟩ := sorted_median_correct key w xs hw hm
  obtain ⟨b,_,hb,hy⟩ := select_correct key w xs hw hm
  rw [ha,hb]
  exact congrArg some (unique hw hx hy)

/-- Compute one weighted median for each projection. -/
noncomputable def linearLocation (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α) :
    Option (ℝ × ℝ) × ℕ :=
  let a := select (Prod.fst ∘ key) w xs
  let b := select (Prod.snd ∘ key) w xs
  (a.1.bind (fun x => b.1.map (fun y => (x,y))),a.2+b.2)

theorem linear_location (key : α → ℝ × ℝ) (w : α → ℝ) (xs : List α)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (hm : 0 < mass w xs) :
    (∃ p, (linearLocation key w xs).1 = some p ∧
      ∀ q, manhattan key w xs p ≤ manhattan key w xs q) ∧
    (linearLocation key w xs).2 ≤ 806*xs.length := by
  obtain ⟨a,_,ha,hx⟩ := select_correct (Prod.fst ∘ key) w xs hw hm
  obtain ⟨b,_,hb,hy⟩ := select_correct (Prod.snd ∘ key) w xs hw hm
  have A := (select_work (Prod.fst ∘ key) w xs).2
  have B := (select_work (Prod.snd ∘ key) w xs).2
  refine ⟨⟨((key a).1,(key b).2),by simp [linearLocation,ha,hb], fun q =>
    two_dimensional key w xs _ q hw hx hy⟩,?_⟩
  unfold linearLocation
  dsimp only
  omega

end CLRS.OrderStats.Weighted
