import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Linear.Column
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace CLRS.Linear.Column
open Finset

abbrev Seq (α : Type*) := ℕ → α

def sorted {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α) : Fin n → α :=
  a ∘ Tuple.sort a

theorem sorted_mono {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α) :
    Monotone (sorted a) := Tuple.monotone_sort a

theorem sorted_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} (f : α → β) (h : Monotone f) (a : Fin n → α) :
    sorted (f ∘ a) = f ∘ sorted a := by
  symm
  exact Tuple.unique_monotone (h.comp (sorted_mono a)) (sorted_mono (f ∘ a))

def zeros {n : ℕ} (a : Fin n → Bool) : ℕ := ∑ i, if a i then 0 else 1

theorem zeros_perm {n : ℕ} (a : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    zeros (a ∘ σ) = zeros a := Equiv.sum_comp σ (fun i => if a i then 0 else 1)

theorem zeros_card {n : ℕ} (a : Fin n → Bool) :
    zeros a = Fintype.card {i // a i ≤ false} := by
  rw [Fintype.card_subtype, Finset.card_filter]
  apply sum_congr rfl
  intro i _
  cases h : a i <;> simp [h, show ¬true ≤ false by decide]

theorem sorted_zero {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    sorted a i = false ↔ i.val < zeros a := by
  have H := Tuple.lt_card_le_iff_apply_le_of_monotone (sorted a) false (sorted_mono a) i
  rw [← zeros_card,sorted,zeros_perm] at H
  change i.val < zeros a ↔ sorted a i ≤ false at H
  cases h : sorted a i <;> simp_all

theorem sorted_one {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    sorted a i = true ↔ zeros a ≤ i.val := by
  have h := not_congr (sorted_zero a i)
  simpa only [Bool.not_eq_false,not_lt] using h

theorem zeros_le {n : ℕ} (a : Fin n → Bool) : zeros a ≤ n := by
  rw [zeros_card]
  simpa using Fintype.card_subtype_le (fun i => a i ≤ false)

theorem zeros_lower {n z : ℕ} (a : Fin n → Bool) (hz : z ≤ n)
    (h : ∀ i, i.val < z → a i = false) : z ≤ zeros a := by
  rw [zeros_card]
  exact (Fintype.card_le_of_injective (f := fun i : Fin z =>
    ⟨⟨i.val,i.isLt.trans_le hz⟩,le_of_eq (h _ i.isLt)⟩)
    (fun _ _ h => Fin.ext (congrArg (fun j => j.val.val) h))).trans' (by simp)

theorem zeros_upper {n z : ℕ} (a : Fin n → Bool)
    (h : ∀ i, z ≤ i.val → a i = true) : zeros a ≤ z := by
  rw [zeros_card]
  have lt (i : {i // a i ≤ false}) : i.val.val < z := by
    by_contra! e
    exact (by decide : ¬ true ≤ false) (by rw [← h _ e]; exact i.property)
  have e := Fintype.card_le_of_injective (f := fun i : {i // a i ≤ false} => (⟨i.val.val,lt i⟩ : Fin z))
    (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun j : Fin z => j.val) h)))
  simpa using e

/-- Sort a contiguous block, and return the indicated element. -/
def contiguous {α : Type*} [LinearOrder α] (size start : ℕ) (a : Seq α) (i : Fin size) : α :=
  sorted (fun j : Fin size => a (start+j.val)) i

/-- Sort the stride-s columns and write the answer back in row-major order.
This implements the combined steps 2, 3 and 4. -/
def strided {α : Type*} [LinearOrder α] (r s : ℕ) (a : Seq α) (i : ℕ) : α :=
  if h : i/s < r then
    sorted (fun j : Fin r => a (j.val*s+i%s)) ⟨i/s,h⟩
  else a i

/-- Column sorting in column-major order. -/
def columns {α : Type*} [LinearOrder α] (r : ℕ) (a : Seq α) (i : ℕ) : α :=
  if h : 0 < r then contiguous r ((i/r)*r) a ⟨i%r,Nat.mod_lt _ h⟩ else a i

/-- Sort columns after shifting right by half a column. The first and
last blocks are truncated, equivalent to sorting with sentinel padding. -/
def shifted {α : Type*} [LinearOrder α] (r n : ℕ) (a : Seq α) (i : ℕ) : α :=
  let half := r/2
  if e : i < half then contiguous half 0 a ⟨i,e⟩
  else if 0 < r then
    let start := half + ((i-half)/r)*r
    let size := min r (n-start)
    if b : (i-half)%r < size then contiguous size start a ⟨(i-half)%r,b⟩
    else a i
  else a i

def columnsort {α : Type*} [LinearOrder α] (r s : ℕ) (a : Seq α) : Seq α :=
  shifted r (r*s) (columns r (strided r s (columns r a)))

theorem contiguous_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (h : Monotone f) (size start : ℕ) (a : Seq α) (i : Fin size) :
    contiguous size start (f ∘ a) i = f (contiguous size start a i) :=
  congrFun (sorted_map f h _) i

theorem columns_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (h : Monotone f) (r : ℕ) (a : Seq α) :
    columns r (f ∘ a) = f ∘ columns r a := by
  funext i
  unfold columns
  split <;> simp only [Function.comp_apply,contiguous_map f h]

theorem strided_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (h : Monotone f) (r s : ℕ) (a : Seq α) :
    strided r s (f ∘ a) = f ∘ strided r s a := by
  funext i
  by_cases e : i / s < r
  · simp only [strided,dif_pos e,Function.comp_apply]
    exact congrFun (sorted_map f h _) _
  · simp [strided,e]

theorem shifted_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (h : Monotone f) (r n : ℕ) (a : Seq α) :
    shifted r n (f ∘ a) = f ∘ shifted r n a := by
  funext i
  unfold shifted
  dsimp
  split
  · exact contiguous_map f h _ _ _ _
  · split
    · split
      · exact contiguous_map f h _ _ _ _
      · rfl
    · rfl

theorem columnsort_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (h : Monotone f) (r s : ℕ) (a : Seq α) :
    columnsort r s (f ∘ a) = f ∘ columnsort r s a := by
  simp only [columnsort,columns_map f h,strided_map f h,shifted_map f h]

theorem columnsort_reduce {α : Type*} [LinearOrder α] (r s : ℕ)
    (binary : ∀ a : Seq Bool, ∀ i j, i ≤ j → j < r*s →
      columnsort r s a i ≤ columnsort r s a j) (a : Seq α) :
    ∀ i j, i ≤ j → j < r*s → columnsort r s a i ≤ columnsort r s a j := by
  intro i j ij hj
  by_contra! e
  have t := binary (threshold (columnsort r s a j) ∘ a) i j ij hj
  rw [columnsort_map _ (mono_threshold _)] at t
  exact (by decide : ¬ true ≤ false) (by
    simpa only [Function.comp_apply,(inversion_threshold e).1,(inversion_threshold e).2] using t)

end CLRS.Linear.Column
