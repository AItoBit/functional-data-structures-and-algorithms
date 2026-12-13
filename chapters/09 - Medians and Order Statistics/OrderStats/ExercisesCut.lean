import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

/-! # A rank-certified selection cut

A black box selects a rank using a linear-time comparison selection
routine. A single partition pass plus a split of the tied keys gives
two sublists of precisely the requested lengths, even with repetitions.
-/
namespace CLRS.OrderStats.Exercises
variable {α : Type*} [LinearOrder α]

def LT (xs : List α) (x : α) := xs.filter fun y => decide (y < x)
def EQ (xs : List α) (x : α) := xs.filter fun y => decide (y = x)
def GT (xs : List α) (x : α) := xs.filter fun y => decide (x < y)

def IsRank (x : α) (xs : List α) (r : ℕ) :=
  (LT xs x).length ≤ r ∧ r < (LT xs x).length+(EQ xs x).length

structure Selector (α : Type*) [LinearOrder α] where
  run : List α → ℕ → Option α
  valid : ∀ (xs : List α) (r : ℕ), r < xs.length → ∃ x, run xs r = some x ∧ IsRank x xs r

structure Cut (xs : List α) (r : ℕ) where
  low : List α
  pivot : α
  high : List α
  perm : (low ++ pivot :: high).Perm xs
  lowLength : low.length = r
  lowOrder : ∀ y ∈ low, y ≤ pivot
  highOrder : ∀ y ∈ high, pivot ≤ y

theorem Cut.highLength {xs : List α} {r : ℕ} (c : Cut xs r) :
    c.high.length = xs.length-r-1 := by
  have E := c.perm.length_eq
  simp only [List.length_append,List.length_cons,c.lowLength] at E
  omega

theorem cut_perm (xs : List α) (x : α) : (LT xs x ++ EQ xs x ++ GT xs x).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rcases lt_trichotomy y x with h|h|h
    · simpa [LT,EQ,GT,h,ne_of_lt h,not_lt.mpr h.le] using ih.cons y
    · subst y
      simp only [LT,EQ,GT,List.filter_cons,lt_irrefl,decide_false,Bool.false_eq_true,
        ↓reduceIte,decide_true,List.append_assoc] at *
      exact List.perm_middle.trans (ih.cons x)
    · have he : ¬ y = x := h.ne'
      have hn : ¬ y < x := not_lt.mpr h.le
      simp only [LT,EQ,GT,List.filter_cons,he,hn,h,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] at *
      exact List.perm_middle.trans (ih.cons y)

private theorem eq_values {xs : List α} {x : α} {y : α} (hy : y ∈ EQ xs x) : y = x := by
  exact of_decide_eq_true (List.mem_filter.mp hy).2

private theorem eq_split {xs : List α} {x : α} {j : ℕ} (hj : j < (EQ xs x).length) :
    (EQ xs x).take j ++ x :: (EQ xs x).drop (j+1) = EQ xs x := by
  have E := List.take_append_drop j (EQ xs x)
  have he : (EQ xs x)[j] = x := eq_values (List.getElem_mem hj)
  rw [← List.getElem_cons_drop (l := EQ xs x) (i := j) hj] at E
  rw [he] at E
  exact E

def Selector.cut (select : Selector α) (xs : List α) (r : ℕ) (hr : r < xs.length) : Cut xs r := by
  let ret := select.run xs r
  have hv := select.valid xs r hr
  have h : ret.isSome := by
    obtain ⟨x,hx,_⟩ := hv
    simp [ret,hx]
  let x := ret.get h
  have R : IsRank x xs r := by
    obtain ⟨y,hy,hR⟩ := hv
    have e : x = y := by simp [x,ret,hy]
    exact e.symm ▸ hR
  let j := r-(LT xs x).length
  have hj : j < (EQ xs x).length := by have a := R.1; have b := R.2; unfold j; omega
  let es := (EQ xs x).take j
  let fs := (EQ xs x).drop (j+1)
  have f : es ++ x :: fs = EQ xs x := eq_split hj
  refine ⟨LT xs x ++ es, x, fs ++ GT xs x, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, show es ++ x :: (fs ++ GT xs x) = (es ++ x :: fs) ++ GT xs x by simp [List.append_assoc], f]
    simpa [List.append_assoc] using cut_perm xs x
  · rw [List.length_append, List.length_take, min_eq_left hj.le]
    have a := R.1
    unfold j
    omega
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact (show y < x from of_decide_eq_true (List.mem_filter.mp hy).2).le
    · exact (eq_values (List.mem_of_mem_take hy)).le
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact (eq_values (List.mem_of_mem_drop hy)).ge
    · exact (show x < y from of_decide_eq_true (List.mem_filter.mp hy).2).le

end CLRS.OrderStats.Exercises
