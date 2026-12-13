import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The oil-pipeline exercise (9.3-9)

The length of every shortest north-south spur is an absolute difference.
A median minimizes the sum. The two sides of the median are counted
with multiplicity, so several wells can have the same latitude. -/
namespace CLRS.OrderStats.Exercises

def distance (t : ℝ) (ys : List ℝ) : ℝ := (ys.map fun y => |y-t|).sum

private theorem distance_append (t : ℝ) (xs ys : List ℝ) :
    distance t (xs++ys) = distance t xs + distance t ys := by simp [distance,List.sum_append]

private theorem distance_le_of_pointwise (l : List ℝ) (a b : ℝ → ℝ)
    (h : ∀ x ∈ l, a x ≤ b x) : (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem sum_add_const (f : ℝ → ℝ) (c : ℝ) (l : List ℝ) :
    (l.map fun x => f x + c).sum = (l.map f).sum + (l.length : ℝ)*c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,ih]
    linarith

theorem median_min_right {m t : ℝ} (hmt : m ≤ t) (ls rs : List ℝ)
    (balance : rs.length ≤ ls.length)
    (low : ∀ y ∈ ls, y ≤ m) :
    distance m (ls++rs) ≤ distance t (ls++rs) := by
  have E : distance t ls = distance m ls + (ls.length:ℝ)*(t-m) := by
    unfold distance
    rw [← sum_add_const]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [abs_of_nonpos (sub_nonpos.mpr ((low x hx).trans hmt)),
      abs_of_nonpos (sub_nonpos.mpr (low x hx))]
    linarith
  have R : distance m rs ≤ distance t rs + (rs.length:ℝ)*(t-m) := by
    unfold distance
    rw [← sum_add_const]
    apply distance_le_of_pointwise
    intro x _
    simpa [abs_of_nonneg (sub_nonneg.mpr hmt)] using abs_sub_le x t m
  rw [distance_append,distance_append,E]
  have Q : (rs.length:ℝ)*(t-m) ≤ (ls.length:ℝ)*(t-m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast balance) (sub_nonneg.mpr hmt)
  linarith

theorem median_min_left {m t : ℝ} (htm : t ≤ m) (ls rs : List ℝ)
    (balance : ls.length ≤ rs.length)
    (high : ∀ y ∈ rs, m ≤ y) :
    distance m (ls++rs) ≤ distance t (ls++rs) := by
  have E : distance t rs = distance m rs + (rs.length:ℝ)*(m-t) := by
    unfold distance
    rw [← sum_add_const]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [abs_of_nonneg (sub_nonneg.mpr (htm.trans (high x hx))),
      abs_of_nonneg (sub_nonneg.mpr (high x hx))]
    linarith
  have L : distance m ls ≤ distance t ls + (ls.length:ℝ)*(m-t) := by
    unfold distance
    rw [← sum_add_const]
    apply distance_le_of_pointwise
    intro x _
    simpa [abs_of_nonpos (sub_nonpos.mpr htm)] using abs_sub_le x t m
  rw [distance_append,distance_append,E]
  have Q : (ls.length:ℝ)*(m-t) ≤ (rs.length:ℝ)*(m-t) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast balance) (sub_nonneg.mpr htm)
  linarith

/-- A pivot with balanced sides minimizes the total length for every
pipeline position, including when its value is repeated. -/
theorem pipeline_optimal {m : ℝ} {ls rs ys : List ℝ}
    (p : (ls ++ m :: rs).Perm ys)
    (low : ∀ y ∈ ls, y ≤ m) (high : ∀ y ∈ rs, m ≤ y)
    (almost : ls.length ≤ rs.length+1 ∧ rs.length ≤ ls.length+1) (t : ℝ) :
    distance m ys ≤ distance t ys := by
  unfold distance
  rw [← (p.map (fun y => |y-m|)).sum_eq, ← (p.map (fun y => |y-t|)).sum_eq]
  change distance m (ls ++ m :: rs) ≤ distance t (ls ++ m :: rs)
  rcases le_total m t with h|h
  · have R := median_min_right h (ls++[m]) rs (by simpa using almost.2) (by
      intro y hy
      rcases List.mem_append.mp hy with e|e
      · exact low y e
      · exact le_of_eq (List.mem_singleton.mp e))
    simpa using R
  · exact median_min_left h ls (m::rs) (by simpa using almost.1) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact le_rfl
      · exact high y e)

end CLRS.OrderStats.Exercises
