import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

namespace CLRS.DynamicProgramming.MergeRecursion

/-- Preorder recursion trace for a segment of length 2^h at start i.
Pairs record (start, width), so subproblems on disjoint halves differ. -/
def trace (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(i,1)]
  | h+1 => (i,2^(h+1)) :: (trace i h ++ trace (i+2^h) h)

theorem inside (i h : ℕ) {j : ℕ × ℕ} (hj : j ∈ trace i h) :
    i ≤ j.1 ∧ 0 < j.2 ∧ j.1+j.2 ≤ i+2^h := by
  induction h generalizing i j with
  | zero =>
    simp [trace] at hj
    subst j
    simp
  | succ h ih =>
    rw [trace, List.mem_cons, List.mem_append] at hj
    have e : 2^(h+1) = 2^h*2 := by rw [pow_succ]
    have pos : 0 < (2:ℕ)^h := by positivity
    rcases hj with rfl | l | r
    · simp [e,pos]
    · have a := ih i l
      rw [e]
      omega
    · have a := ih (i+2^h) r
      rw [e]
      omega

theorem distinct (i h : ℕ) : (trace i h).Nodup := by
  induction h generalizing i with
  | zero => simp [trace]
  | succ h ih =>
    rw [trace, List.nodup_cons, List.nodup_append]
    refine ⟨?_,ih _,ih _,?_⟩
    · intro a
      rw [List.mem_append] at a
      have e : 2^(h+1) = 2^h*2 := by rw [pow_succ]
      have pos : 0 < (2:ℕ)^h := by positivity
      rcases a with a | a
      · have := inside _ _ a
        simp only [e] at this
        omega
      · have := inside _ _ a
        omega
    · intro a al ar
      have l := inside _ _ al
      have r := inside _ _ ar
      omega

theorem trace_length (i h : ℕ) : (trace i h).length + 1 = 2^(h+1) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    have l := ih i
    have r := ih (i+2^h)
    simp only [trace, List.length_cons,List.length_append, pow_succ]
    simp only [pow_succ] at l r
    omega

/-- Exercise 15.3-2 shown as a preorder listing of the full recursion tree. -/
theorem exercise_tree : trace 0 4 =
    [(0,16),(0,8),(0,4),(0,2),(0,1),(1,1),(2,2),(2,1),(3,1),
     (4,4),(4,2),(4,1),(5,1),(6,2),(6,1),(7,1),
     (8,8),(8,4),(8,2),(8,1),(9,1),(10,2),(10,1),(11,1),
     (12,4),(12,2),(12,1),(13,1),(14,2),(14,1),(15,1)] := by decide

end CLRS.DynamicProgramming.MergeRecursion
