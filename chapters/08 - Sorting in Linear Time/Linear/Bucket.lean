import Mathlib.Data.List.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic

/-! # Bucket sort

Distribute keys by a bucket index, sort each bucket and concatenate
in bucket order. The function array models indexed lookup and update.
-/
namespace CLRS.Linear.Bucket
variable {α β : Type*} [LinearOrder β] {m : ℕ}

def put (B : Fin m → List α) (i : Fin m) (x : α) : Fin m → List α :=
  fun j => if i = j then x :: B j else B j

def distribute (idx : α → Fin m) : List α → Fin m → List α
  | [] => fun _ => []
  | x :: xs => put (distribute idx xs) (idx x) x

theorem distribute_eq (idx : α → Fin m) (xs : List α) (i : Fin m) :
    distribute idx xs i = xs.filter (fun x => decide (idx x = i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [distribute,put,List.filter_cons,ih]

theorem flatten_put (B : Fin m → List α) (i : Fin m) (x : α) :
    (List.ofFn (put B i x)).flatten.Perm (x :: (List.ofFn B).flatten) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ,put, Ne.symm (Fin.succ_ne_zero _)]
    · have h := ih (fun j : Fin m => B j.succ) j
      have e : (fun k : Fin m => put B j.succ x k.succ) = put (fun k => B k.succ) j x := by
        funext k
        simp [put,Fin.succ_inj]
      rw [List.ofFn_succ,List.flatten_cons,e]
      simp only [put,Fin.succ_ne_zero,if_false] at *
      rw [List.ofFn_succ,List.flatten_cons]
      exact ((List.Perm.refl (B 0)).append h).trans List.perm_middle

theorem distribute_perm (idx : α → Fin m) (xs : List α) :
    (List.ofFn (distribute idx xs)).flatten.Perm xs := by
  induction xs with
  | nil => simp [distribute]
  | cons x xs ih => exact (flatten_put _ _ _).trans (ih.cons x)

def sortedBuckets (key : α → β) (idx : α → Fin m) (xs : List α) : Fin m → List α :=
  fun i => (distribute idx xs i).insertionSort (fun a b => key a ≤ key b)

def sort (key : α → β) (idx : α → Fin m) (xs : List α) : List α :=
  (List.ofFn (sortedBuckets key idx xs)).flatten

theorem flatten_perm (A B : Fin m → List α) (h : ∀ i, (A i).Perm (B i)) :
    (List.ofFn A).flatten.Perm (List.ofFn B).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih _ _ (fun j => h j.succ))

theorem flatten_sorted (key : α → β) (B : Fin m → List α)
    (inside : ∀ i, (B i).Pairwise (fun a b => key a ≤ key b))
    (cross : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, key x ≤ key y) :
    (List.ofFn B).flatten.Pairwise (fun a b => key a ≤ key b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.pairwise_append]
    refine ⟨inside 0,ih _ (fun j => inside j.succ) (fun i j e => cross _ _ (Fin.succ_lt_succ_iff.mpr e)),?_⟩
    intro x hx y hy
    obtain ⟨ys,hys,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hys
    exact cross _ _ (Fin.succ_pos j) x hx y hy

theorem sort_spec (key : α → β) (idx : α → Fin m) (xs : List α)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, idx a < idx b → key a ≤ key b) :
    (sort key idx xs).Perm xs ∧ (sort key idx xs).Pairwise (fun a b => key a ≤ key b) := by
  have P (i) := List.perm_insertionSort (fun a b : α => key a ≤ key b) (distribute idx xs i)
  refine ⟨(flatten_perm _ _ P).trans (distribute_perm _ _),?_⟩
  apply flatten_sorted
  · intro j
    letI : IsTotal α (fun a b => key a ≤ key b) := ⟨fun a b => le_total _ _⟩
    letI : IsTrans α (fun a b => key a ≤ key b) := ⟨fun _ _ _ a b => le_trans a b⟩
    exact List.sorted_insertionSort _ _
  · intro i j hij x hx y hy
    have X := (P i).mem_iff.mp hx
    have Y := (P j).mem_iff.mp hy
    rw [distribute_eq] at X Y
    obtain ⟨hx,ex⟩ := List.mem_filter.mp X
    obtain ⟨hy,ey⟩ := List.mem_filter.mp Y
    exact h x hx y hy (by rw [of_decide_eq_true ex,of_decide_eq_true ey]; exact hij)

end CLRS.Linear.Bucket
