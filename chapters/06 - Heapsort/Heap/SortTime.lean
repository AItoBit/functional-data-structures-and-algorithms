import Heap.SortBest
import Heap.BuildCosts
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! # Total measured heapsort work

Charge one unit per heapify start and one per downward swap during
construction, plus one per extraction and one per downward swap during
sorting. Every visited node takes a bounded number of primitive operations
in the usual random-access array model.
-/
namespace CLRS.Heap.Sort
open Filter Real Asymptotics

variable {α : Type*} [LinearOrder α]

def work (n : ℕ) (A : Arr α) :=
  (Build.counted n (n/2) A).2 + (loop n (Build.build n A)).2

theorem work_upper (n : ℕ) (A : Arr α) :
    work n A ≤ n/2 + n + (n-1)*(Nat.log 2 n + 1) :=
  Nat.add_le_add (Build.build_linear n A).2 (loop_bound n (Build.build n A))

theorem work_lower {n : ℕ} {A : Arr α} (hn : 512 ≤ n)
    (inj : Set.InjOn A (Set.Icc 1 n)) : n * Nat.log 2 n ≤ 32 * work n A :=
  (best_case_distinct hn inj).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem worst_case_witness (n : ℕ) (hn : 512 ≤ n) :
    ∃ A : Arr ℕ, n * Nat.log 2 n ≤ 32 * work n A :=
  ⟨id,work_lower hn (fun _ _ _ _ h => h)⟩

private theorem floor_log (n : ℕ) (hn : 2 ≤ n) :
    logb 2 n / 2 ≤ (Nat.log 2 n : ℝ) ∧ (Nat.log 2 n : ℝ) ≤ logb 2 n := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hp : (0:ℝ) < n := by positivity
  have hc : (n:ℝ) ≤ (2:ℝ) ^ (Nat.log 2 n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hu := logb_le_logb_of_le hb hp hc
  rw [logb_pow,logb_self_eq_one hb,mul_one,Nat.cast_add,Nat.cast_one] at hu
  have hl : (1:ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.le_log_of_pow_le (x:=1) (by decide : 1 < 2) hn
  exact ⟨by linarith,Real.natLog_le_logb n 2⟩

theorem time_upper (A : ℕ → Arr α) :
    (fun n => (work n (A n):ℝ)) =O[atTop] (fun n => n * logb 2 n) := by
  apply IsBigO.of_bound 4
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp := floor_log n hn
  have h₁ : 1 ≤ logb 2 n := by
    have e := logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hn : (2:ℝ) ≤ n)
    simpa [logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using e
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  have e : work n (A n) ≤ n+n+n*(Nat.log 2 n + 1) := by
    exact (work_upper _ _).trans (Nat.add_le_add
      (Nat.add_le_add_right (Nat.div_le_self _ _) _)
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have e' : (work n (A n):ℝ) ≤ n+n+n*((Nat.log 2 n:ℝ)+1) := by exact_mod_cast e
  have q : (n:ℝ) * (Nat.log 2 n:ℝ) ≤ n * logb 2 n :=
    mul_le_mul_of_nonneg_left hp.2 (by positivity)
  have r : (n:ℝ) ≤ n * logb 2 n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ n by positivity)
  nlinarith

theorem distinct_time (A : ℕ → Arr α)
    (inj : ∀ n, Set.InjOn (A n) (Set.Icc 1 n)) :
    (fun n => (work n (A n):ℝ)) =Θ[atTop] (fun n => n * logb 2 n) := by
  refine ⟨time_upper A,IsBigO.of_bound 64 ?_⟩
  filter_upwards [eventually_ge_atTop 512] with n hn
  have hp := floor_log n (by omega)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith [hp.2, (Nat.cast_nonneg (Nat.log 2 n) : (0:ℝ) ≤ Nat.log 2 n)])),
    Real.norm_of_nonneg (by positivity)]
  have l : (n:ℝ) * (Nat.log 2 n:ℝ) ≤ 32 * (work n (A n):ℝ) := by
    exact_mod_cast work_lower hn (inj n)
  have q := mul_le_mul_of_nonneg_left hp.1 (show (0:ℝ) ≤ n by positivity)
  linarith

end CLRS.Heap.Sort
