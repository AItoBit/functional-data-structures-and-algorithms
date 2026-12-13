import DynamicProgramming.KnuthBST
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CLRS.DynamicProgramming.OptimalBST

open scoped BigOperators

/-- Each of the N-i cells in a length-(i+1) row tries i+1 roots. -/
def rootTrials (N : ℕ) := ∑ i ∈ Finset.range N, (N-i)*(i+1)
def intervalCount (N : ℕ) := ∑ i ∈ Finset.range N, (i+1)

theorem interval_count (N : ℕ) : 2*intervalCount N = N*(N+1) := by
  induction N with
  | zero => simp [intervalCount]
  | succ N ih =>
    unfold intervalCount at *
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

theorem full_trials_step (N : ℕ) : rootTrials (N+1) = rootTrials N + intervalCount (N+1) := by
  unfold rootTrials intervalCount
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f:=fun i => i+1)]
  simp only [Nat.add_sub_cancel_left, one_mul]
  have h : (∑ i ∈ Finset.range N, (N+1-i)*(i+1)) =
      (∑ i ∈ Finset.range N, (N-i)*(i+1)) + ∑ i ∈ Finset.range N, (i+1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have e : N+1-i=(N-i)+1 := by have := Finset.mem_range.mp hi; omega
    rw [e, Nat.add_mul, one_mul]
  rw [h]
  omega

theorem full_trials_exact (N : ℕ) : 6*rootTrials N = N*(N+1)*(N+2) := by
  induction N with
  | zero => simp [rootTrials]
  | succ N ih =>
    rw [full_trials_step, Nat.mul_add, ih]
    have h := interval_count (N+1)
    nlinarith

/-- Computing weights directly from the probabilities costs only another
constant multiple of cubic work when done once per interval. -/
def directWeightReads (N : ℕ) := ∑ i ∈ Finset.range N, (N-i)*(2*(i+1)+1)

theorem direct_weight_work (N : ℕ) :
    directWeightReads N = 2*rootTrials N + intervalCount N := by
  unfold directWeightReads rootTrials intervalCount
  rw [Finset.mul_sum]
  have reflected := Finset.sum_range_reflect (fun i : ℕ => i+1) N
  have E : (∑ i ∈ Finset.range N, (N-i)) = ∑ i ∈ Finset.range N, (i+1) := by
    rw [← reflected]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  rw [← E, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def rowTrials (N n : ℕ) (a : Table) :=
  ∑ i ∈ Finset.range (N-n), (hiBound a i n - loBound a i n + 1)

theorem row_linear (p q : ℕ → ℚ) (N n : ℕ) (hn : n<N) (law : RootLaw p q N) :
    rowTrials N n (knuthTable p q N n) ≤ 2*N := by
  rw [knuth_eq p q N law n]
  by_cases e : n=0
  · subst n
    simp [rowTrials,loBound,hiBound]
    omega
  · let a := table p q N n
    let r (i : ℕ) := i + (get a i n).split
    have splitBound (i : ℕ) (fit : i+n ≤ N) : (get a i n).split < n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
      rw [get_next p q N i k fit]
      exact Nat.lt_succ_of_le (choose_hit ..).1
    have mono : ∀ i < N-n, r i ≤ r (i+1) := by
      intro i hi
      obtain ⟨l,u⟩ := law i n (by omega) (by omega)
      dsimp [r,a]
      omega
    have bound : r (N-n) ≤ N := by
      have h := splitBound (N-n) (by omega)
      dsimp [r]
      omega
    have eq (m : ℕ) : (∑ i ∈ Finset.range m, (r (i+1)-r i+1)) = windowTrials r m := by
      induction m with
      | zero => simp [windowTrials]
      | succ m ih => rw [Finset.sum_range_succ,windowTrials,ih]
    have row : rowTrials N n a = ∑ i ∈ Finset.range (N-n), (r (i+1)-r i+1) := by
      unfold rowTrials
      apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      have l := splitBound i (by omega)
      have u := splitBound (i+1) (by omega)
      unfold loBound hiBound r
      rw [min_eq_right l.le, min_eq_right (by omega : (get a (i+1) n).split+1 ≤ n)]
      omega
    rw [row,eq]
    exact windows_linear r _ _ (by omega) mono bound

def knuthTrials (p q : ℕ → ℚ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => knuthTrials p q N n + rowTrials N n (knuthTable p q N n)

theorem knuth_quadratic (p q : ℕ → ℚ) (N n : ℕ) (hn : n ≤ N) (law : RootLaw p q N) :
    knuthTrials p q N n ≤ 2*N*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (by omega)
    have r := row_linear p q N n (by omega) law
    simp only [knuthTrials, Nat.mul_add, Nat.mul_one]
    omega

theorem knuth_lower (p q : ℕ → ℚ) (N n : ℕ) (hn : n ≤ N) :
    n*(2*N+1-n) ≤ 2*knuthTrials p q N n := by
  induction n with
  | zero => simp [knuthTrials]
  | succ n ih =>
    have h := ih (by omega)
    have per : N-n ≤ rowTrials N n (knuthTable p q N n) := by
      unfold rowTrials
      calc
        _ = ∑ _ ∈ Finset.range (N-n), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun _ _ => by omega)
    have e : 2*N+1-(n+1)=2*N-n := by omega
    have e' : 2*N+1-n=2*N-n+1 := by omega
    rw [e'] at h
    rw [knuthTrials,e]
    have w : 2*N-n=n+2*(N-n) := by omega
    rw [w] at h ⊢
    nlinarith only [h,per]

theorem knuth_full_bounds (p q : ℕ → ℚ) (N : ℕ) (law : RootLaw p q N) :
    N*(N+1) ≤ 2*knuthTrials p q N N ∧ knuthTrials p q N N ≤ 2*N*N := by
  refine ⟨?_,knuth_quadratic p q N N le_rfl law⟩
  have h := knuth_lower p q N N le_rfl
  have e : 2*N+1-N=N+1 := by omega
  simpa only [e] using h

end CLRS.DynamicProgramming.OptimalBST
