import Prob.Shuffle

/-! # Exercises 5.3-2 to 5.3-4

A counterexample at every size n ≥ 3 is obtained for each proposed
shuffle. Uniform position marginals are checked separately. -/

namespace CLRS.Prob.Shuffle
open Finset Equiv

/-- Kelp's procedure on n+1 slots makes n choices. The first draw
ranges over the n positions strictly after the current slot. -/
def kelp : (n : ℕ) → Trace n → Order (n+1)
  | 0, _ => 1
  | n+1, (j,t) => swapThen j.succ (kelp n t)

theorem kelp_moves_first {n : ℕ} (t : Trace (n+1)) :
    kelp (n+1) t 0 ≠ 0 := by
  rcases t with ⟨j,t⟩
  simp [kelp]

theorem kelp_avoids_identity {n : ℕ} (t : Trace (n+1)) : kelp (n+1) t ≠ 1 :=
  fun h => kelp_moves_first t (by rw [h]; rfl)

/-- 5.3-2. Excluding the identity succeeds. Generating every other
order fails, since even a swap in the final two slots can fix slot zero. -/
theorem kelp_omits (n : ℕ) :
    ∃ σ : Order (n+3), σ ≠ 1 ∧ chance (fun t => kelp (n+2) t = σ) = 0 := by
  let i : Fin (n+3) := ⟨n+1, by omega⟩
  let j : Fin (n+3) := ⟨n+2, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hi : (0 : Fin (n+3)) ≠ i := by simp [i]
  have hj : (0 : Fin (n+3)) ≠ j := by simp [j]
  refine ⟨Equiv.swap i j, ?_, ?_⟩
  · intro h
    apply hij
    simpa [h] using (swap_apply_left i j)
  · have h (t : Trace (n+2)) : kelp (n+2) t ≠ Equiv.swap i j :=
      fun he => kelp_moves_first t (by rw [he,swap_apply_of_ne_of_ne hi hj])
    simp [chance,h]

/-- Perform all unrestricted swaps in order. Multiplication on the
right changes array slots, so the first swap acts on the input first. -/
def swapAll {n : ℕ} (draw : Fin n → Fin n) : Order n :=
  (List.ofFn (fun i => Equiv.swap i (draw i))).foldr (· * ·) 1

/-- On a finite uniform source the number of input traces must be
divisible by the number of target orders if the output is uniform. -/
theorem uniform_dvd {Ω : Type*} [Fintype Ω] {n : ℕ} (f : Ω → Order n)
    (hu : ∀ σ, chance (fun t => f t = σ) = 1 / (n.factorial:ℝ)) :
    n.factorial ∣ Fintype.card Ω := by
  by_cases h : Fintype.card Ω = 0
  · rw [h]; exact dvd_zero _
  have hx := hu 1
  unfold chance at hx
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr h)
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'), one_mul, mul_comm] at hx
  refine ⟨#{t | f t = 1}, ?_⟩
  exact_mod_cast hx.symm

private theorem indivisible {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : ¬n.factorial ∣ n^k := by
  have hc : Nat.Coprime (n-1) n := (Nat.coprime_self_sub_left (by omega)).mpr (by simp)
  intro h
  have e := (hc.pow_right k).eq_one_of_dvd ((Nat.dvd_factorial (by omega) (by omega)).trans h)
  omega

/-- 5.3-3. Among n^n equally likely traces the output probabilities
cannot all be equal, since n−1 divides n! and is coprime to n. -/
theorem swapAll_nonuniform {n : ℕ} (hn : 3 ≤ n) :
    ¬∀ σ : Order n, chance (fun t => swapAll t = σ) = 1 / (n.factorial:ℝ) := by
  intro h
  have e := uniform_dvd swapAll h
  rw [Fintype.card_fun, Fintype.card_fin] at e
  exact indivisible hn n e

/-- Armstrong's destination map. Offset zero represents the draw n. -/
def cyclic {n : ℕ} [NeZero n] (offset : Fin n) : Order n := Equiv.addRight offset

/-- 5.3-4. Every given position is reached by exactly one offset. -/
theorem cyclic_marginal {n : ℕ} [NeZero n] (i j : Fin n) :
    chance (fun d => cyclic d i = j) = 1 / (n:ℝ) := by
  have h : univ.filter (fun d => cyclic d i = j) = {(Equiv.addLeft i).symm j} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact (Equiv.addLeft i).apply_eq_iff_eq_symm_apply
  unfold chance
  rw [h,card_singleton,Nat.cast_one,Fintype.card_fin]

theorem cyclic_nonuniform {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬∀ σ : Order n, chance (fun d => cyclic d = σ) = 1 / (n.factorial:ℝ) := by
  intro h
  have e := uniform_dvd cyclic h
  rw [Fintype.card_fin] at e
  exact indivisible hn 1 (by simpa)

end CLRS.Prob.Shuffle
