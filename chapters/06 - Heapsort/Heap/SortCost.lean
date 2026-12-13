import Heap.Sort
import Mathlib.Data.Nat.Log

/-! # Extraction cost of heapsort -/

namespace CLRS.Heap.Sort

variable {α : Type*} [LinearOrder α]
open Build

theorem sift_depth (n i : ℕ) (A : Arr α) (hi : i ≤ n) :
    2 ^ (sift n i A).2 * i ≤ n := by
  rw [sift]
  split
  · next h =>
    let t := winner n A i
    have e : 2*i ≤ t := by
      have z := winner_side n A i
      unfold Child at z
      rcases z with z|z
      · exact False.elim (h.2.1.ne (by omega))
      · omega
    have q := sift_depth n t (swap A i t) h.2.2
    change 2 ^ ((sift n t (swap A i t)).2 + 1) * i ≤ n
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ e).trans q
  · simpa using hi
termination_by n+1-i
decreasing_by omega

theorem step_bound (n : ℕ) (A : Arr α) (hn : 1 ≤ n) : (step n A).2 ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  simpa [step] using sift_depth n 1 (exchange (n+1) A) hn

theorem loop_bound (n : ℕ) (A : Arr α) :
    (loop n A).2 ≤ (n-1) * (Nat.log 2 n + 1) := by
  cases n with
  | zero => simp [loop]
  | succ n =>
    cases n with
    | zero => simp [loop]
    | succ k =>
      have h := loop_bound (k+1) (step (k+1) A).1
      have s := step_bound (k+1) A (by omega)
      have m := Nat.log_mono_right (b:=2) (show k+1 ≤ k+2 by omega)
      have q := Nat.mul_le_mul_left k (Nat.add_le_add_right m 1)
      simp only [loop, Nat.add_sub_cancel] at *
      rw [Nat.add_mul]
      rw [Nat.one_mul]
      change (loop (k+1) (step (k+1) A).1).2 + (step (k+1) A).2 + 1 ≤ k * (Nat.log 2 (k+2)+1) + (Nat.log 2 (k+2)+1) 
      omega
termination_by n
decreasing_by omega

theorem loop_lower (n : ℕ) (A : Arr α) : n-1 ≤ (loop n A).2 := by
  cases n with
  | zero => simp [loop]
  | succ n =>
    cases n with
    | zero => simp [loop]
    | succ k =>
      have h := loop_lower (k+1) (step (k+1) A).1
      simp only [loop,Nat.add_sub_cancel] at *
      omega
termination_by n
decreasing_by omega

/-- All-equal keys make the root already ordered at every iteration. -/
theorem equal_keys (x : α) (n : ℕ) :
    loop n (fun _ => x) = ((fun _ => x), n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ k =>
      have e : step (k+1) (fun _ => x) = ((fun _ => x),0) := by
        unfold step exchange
        exact heapify_fixed _ _ _ (fun _ _ _ => le_rfl)
      rw [loop,e,equal_keys x (k+1)]
      simp
termination_by n
decreasing_by omega

end CLRS.Heap.Sort
