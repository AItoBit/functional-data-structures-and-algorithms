import SearchTrees.PermutationReplay
import SearchTrees.HeightExpectation
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace CLRS.SearchTrees.RandomHeight

open Finset RandomFubini QuickCorrespondence RandomDepth
open scoped BigOperators Nat

/-- Uniform mean over all concrete rank permutations, evaluated by repeated
insertion into the empty tree. -/
noncomputable def permutationHeight (n : ℕ) : ℝ :=
  mean (fun p : Equiv.Perm (Fin n) => ((height (run .empty (List.ofFn p)).1 - 1 : ℕ) : ℝ))

theorem permutation_height_eq (n : ℕ) : permutationHeight n = averageHeight n := by
  unfold permutationHeight averageHeight edgeHeight
  rw [← mean_equiv (decodeEquiv n)]
  apply congrArg mean
  funext u
  change ((height (run .empty (List.ofFn (decode n u))).1 - 1 : ℕ) : ℝ) = _
  rw [decode_height]

theorem expected_height :
    permutationHeight =O[Filter.atTop] (fun n : ℕ => Real.log n) := by
  rw [show permutationHeight = averageHeight from funext permutation_height_eq]
  exact averageHeight_isBigO

theorem path_le_height (t : Tree α) : pathLength t ≤ size t * (height t - 1) := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    let m := max (height l) (height r)
    have aux (s : Tree α) (hs : pathLength s ≤ size s * (height s - 1))
        (hm : height s ≤ m) : pathLength s + size s ≤ size s * m := by
      cases s with
      | empty => simp [pathLength, size]
      | node l' x' r' =>
        have hp : 0 < height (.node l' x' r') := by simp [height]
        calc
          _ ≤ size (.node l' x' r') * (height (.node l' x' r') - 1) +
                size (.node l' x' r') := Nat.add_le_add_right hs _
          _ = size (.node l' x' r') * height (.node l' x' r') := by
            rw [← Nat.mul_succ]
            congr 1
          _ ≤ _ := Nat.mul_le_mul_left _ hm
    have cl := aux l hl (le_max_left _ _)
    have cr := aux r hr (le_max_right _ _)
    change pathLength l + pathLength r + size l + size r ≤ (size l + size r + 1) * (m+1-1)
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.add_mul, one_mul]
    omega

/-- Uniform tail probability for unusually high exponential tree height. -/
theorem code_height_tail (n k : ℕ) (hn : 0 < n) :
    mean (fun u : Code n => if (k+3)*Nat.clog 2 (n+3) ≤ levels n u - 1 then (1:ℝ) else 0)
      ≤ (((n : ℝ)+3)^k)⁻¹ := by
  let M : ℝ := ((n : ℝ)+3)^(k+3)
  let f (u : Code n) := if (k+3)*Nat.clog 2 (n+3) ≤ levels n u - 1 then (1:ℝ) else 0
  have E (u : Code n) : M * f u ≤ expHeight n u := by
    unfold f
    split
    · rename_i h
      rw [mul_one, expHeight, if_neg hn.ne']
      have le : n+3 ≤ 2^Nat.clog 2 (n+3) := Nat.le_pow_clog (by decide) _
      have le' : (n : ℝ)+3 ≤ 2^Nat.clog 2 (n+3) := by exact_mod_cast le
      calc
        M ≤ ((2:ℝ)^Nat.clog 2 (n+3))^(k+3) := pow_le_pow_left₀ (by positivity) le' _
        _ = (2:ℝ)^((k+3)*Nat.clog 2 (n+3)) := by rw [Nat.mul_comm (k+3), pow_mul]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h
    · rw [mul_zero]
      exact expHeight_nonneg n u
  have Mpos : 0 < M := by unfold M; positivity
  have h := mean_le E
  rw [mean_scale] at h
  have hb := h.trans (meanExp_cube n)
  change mean f ≤ _
  calc
    mean f ≤ ((n : ℝ)+3)^3 / M := (le_div_iff₀ Mpos).mpr (by simpa only [mul_comm (mean f)] using hb)
    _ = _ := by
      unfold M
      rw [pow_add]
      field_simp [show (n:ℝ)+3 ≠ 0 by positivity]
      ring

/-- Exercise 12.4-5. A uniformly permuted input is processed by stable
first-pivot quicksort. At most a (n+3)^(-k) fraction of those permutations
exceed the displayed O(n log n) comparison threshold. -/
theorem quicksort_permutation_tail (n k : ℕ) (hn : 0 < n) :
    mean (fun p : Equiv.Perm (Fin n) =>
      if n * ((k+3)*Nat.clog 2 (n+3)) < (quick (List.ofFn p)).2.length then (1:ℝ) else 0)
        ≤ (((n:ℝ)+3)^k)⁻¹ := by
  rw [← mean_equiv (decodeEquiv n)]
  refine (mean_le (g := fun u : Code n =>
    if (k+3)*Nat.clog 2 (n+3) ≤ levels n u - 1 then (1:ℝ) else 0) ?_).trans
    (code_height_tail n k hn)
  intro u
  change (if n * ((k+3)*Nat.clog 2 (n+3)) < (quick (List.ofFn (decode n u))).2.length
    then (1:ℝ) else 0) ≤ (if (k+3)*Nat.clog 2 (n+3) ≤ levels n u - 1 then 1 else 0)
  split
  · rename_i h
    rw [quick_pathLength] at h
    have b := path_le_height (run .empty (List.ofFn (decode n u))).1
    rw [run_size, size, List.length_ofFn, zero_add, decode_height] at b
    have le : (k+3)*Nat.clog 2 (n+3) ≤ levels n u - 1 := by
      by_contra! h'
      have c := Nat.mul_le_mul_left n h'.le
      omega
    rw [if_pos le]
  · split <;> norm_num

theorem clog_two_le (n : ℕ) (hn : 1 < n) :
    (Nat.clog 2 n : ℝ) ≤ 1 + Real.log n / Real.log 2 := by
  have hp := Nat.clog_pos (b := 2) (by decide : 1 < 2) (by omega : 2 ≤ n)
  have he : (2 : ℝ)^(Nat.clog 2 n - 1) < n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hl := Real.log_lt_log (show (0:ℝ) < 2^(Nat.clog 2 n - 1) by positivity) he
  rw [Real.log_pow, Nat.cast_sub hp, Nat.cast_one] at hl
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have q := (lt_div_iff₀ pos).mpr hl
  linarith

theorem quicksort_threshold_logarithmic (k : ℕ) :
    (fun n : ℕ => ((n * ((k+3)*Nat.clog 2 (n+3)) : ℕ) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  refine Asymptotics.IsBigO.of_bound ((3 / Real.log 2) * (k+3 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) ≤ n := by positivity
  have hnlg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have b : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have c := Real.log_le_log (show (0:ℝ) < (n:ℝ)+3 by positivity)
    (show (n:ℝ)+3 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at c
  norm_num at c
  have d := clog_two_le (n+3) (by omega)
  push_cast at d
  have e : (Nat.clog 2 (n+3) : ℝ) ≤ 3 * Real.log n / Real.log 2 := by
    apply d.trans
    have H := (one_le_div pos).mpr b
    linarith [div_le_div_of_nonneg_right c pos.le,
      show 2 * Real.log n / Real.log 2 = 2 * (Real.log n / Real.log 2) by ring,
      show 3 * Real.log n / Real.log 2 = 3 * (Real.log n / Real.log 2) by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (mul_nonneg n0 hnlg)]
  push_cast
  calc
    _ ≤ (n:ℝ) * ((k+3) * (3 * Real.log n / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) n0
    _ = _ := by ring

end CLRS.SearchTrees.RandomHeight
