import SearchTrees.RandomCode
import SearchTrees.RandomFubini
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace CLRS.SearchTrees.RandomHeight

open Finset RandomFubini
open scoped BigOperators Nat

/-- Height in levels. The empty tree has zero levels. -/
def levels (n : ℕ) (x : Code n) : ℕ :=
  match n with
  | 0 => 0
  | m+1 =>
      let y := Code.step m x
      1 + max (levels y.1 y.2.2.1) (levels y.1.rev y.2.2.2)
termination_by n
decreasing_by exact y.1.isLt; exact y.1.rev.isLt

theorem levels_zero (u : Code 0) : levels 0 u = 0 := by rw [levels]

theorem levels_step (n : ℕ) (i : Fin (n+1)) (j : Fin (n.choose i)) (l : Code i)
    (r : Code i.rev) :
    levels (n+1) ((Code.step n).symm ⟨i, j, l, r⟩) =
      1 + max (levels i l) (levels i.rev r) := by
  rw [levels]
  rw [Equiv.apply_symm_apply]

theorem levels_pos (n : ℕ) (u : Code (n+1)) : 0 < levels (n+1) u := by
  rw [levels]
  omega

/-- Exponential edge height as in the chapter, including the empty convention. -/
noncomputable def expHeight (n : ℕ) (u : Code n) : ℝ :=
  if n = 0 then 0 else 2^(levels n u - 1)

theorem expHeight_zero (u : Code 0) : expHeight 0 u = 0 := by simp [expHeight]

theorem expHeight_one (u : Code 1) : expHeight 1 u = 1 := by
  rw [← (Code.step 0).symm_apply_apply u]
  generalize Code.step 0 u = v
  obtain ⟨i,j,l,r⟩ := v
  have eq : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst i
  rw [expHeight, if_neg (by decide), levels_step]
  have zl : levels (0 : ℕ) l = 0 := levels_zero l
  have zr : levels (0 : ℕ) r = 0 := levels_zero r
  change (2 : ℝ)^(1 + max (levels 0 l) (levels 0 r) - 1) = 1
  rw [zl, zr]
  norm_num

theorem expHeight_nonneg (n : ℕ) (u : Code n) : 0 ≤ expHeight n u := by
  unfold expHeight
  split <;> positivity

theorem expHeight_step_le (n : ℕ) (hn : 0 < n) (i : Fin (n+1)) (j : Fin (n.choose i))
    (l : Code i) (r : Code i.rev) :
    expHeight (n+1) ((Code.step n).symm ⟨i, j, l, r⟩) ≤
      2 * (expHeight i l + expHeight i.rev r) := by
  have hzero (m : ℕ) (u : Code m) : levels m u = 0 ↔ m = 0 := by
    cases m
    · simp [levels_zero]
    · have hp := levels_pos _ u
      simp [hp.ne']
  have ht : 0 < max (levels i l) (levels i.rev r) := by
    by_contra! h
    have hl := (hzero i l).mp (by omega)
    have hr := (hzero i.rev r).mp (by omega)
    rw [rev_val] at hr
    omega
  by_cases side : levels i.rev r ≤ levels i l
  · have hl : 0 < levels i l := by rwa [max_eq_left side] at ht
    have nz : i.val ≠ 0 := fun h => hl.ne' ((hzero i l).mpr h)
    have hpow : (2:ℝ)^(levels i l) = 2 * 2^(levels i l - 1) := by
      conv_lhs => rw [show levels i l = (levels i l - 1)+1 by omega, pow_succ, mul_comm]
    unfold expHeight
    rw [if_neg (by omega), levels_step, max_eq_left side, if_neg nz]
    simp only [Nat.add_comm 1, Nat.add_sub_cancel]
    rw [hpow]
    have := expHeight_nonneg i.rev r
    unfold expHeight at this
    linarith
  · have side' : levels i l ≤ levels i.rev r := le_of_lt (by omega)
    have hr : 0 < levels i.rev r := by rwa [max_eq_right side'] at ht
    have nz : i.rev.val ≠ 0 := fun h => hr.ne' ((hzero _ r).mpr h)
    have hpow : (2:ℝ)^(levels i.rev r) = 2 * 2^(levels i.rev r - 1) := by
      conv_lhs => rw [show levels i.rev r = (levels i.rev r - 1)+1 by omega, pow_succ, mul_comm]
    unfold expHeight
    rw [if_neg (by omega), levels_step, max_eq_right side', if_neg nz]
    simp only [Nat.add_comm 1, Nat.add_sub_cancel]
    rw [hpow]
    have := expHeight_nonneg i l
    unfold expHeight at this
    linarith

noncomputable def meanExp (n : ℕ) := mean (expHeight n)

theorem mean_scale {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  rw [mean, ← mul_sum, mul_div_assoc, mean]

theorem meanExp_step (n : ℕ) (hn : 0 < n) :
    meanExp (n+1) ≤ 4 / (n+1 : ℝ) * ∑ i ∈ range (n+1), meanExp i := by
  let f (i : Fin (n+1)) (x : Fin (n.choose i) × (Code i × Code i.rev)) :=
    2 * (expHeight i x.2.1 + expHeight i.rev x.2.2)
  have hh : meanExp (n+1) ≤ mean (fun s : Σ i : Fin (n+1), Fin (n.choose i) ×
      (Code i × Code i.rev) => f s.1 s.2) := by
    unfold meanExp
    rw [← mean_equiv (Code.step n).symm (expHeight (n+1))]
    apply mean_le
    rintro ⟨i,j,l,r⟩
    exact expHeight_step_le n hn i j l r
  refine hh.trans_eq ?_
  rw [mean_sigma_uniform (n !) (Nat.factorial_pos n) (code_fiber_card n) f]
  have fib (i : Fin (n+1)) : mean (f i) = 2 * (meanExp i + meanExp i.rev) := by
    letI := shuffle_nonempty i
    unfold f
    rw [mean_scale, mean_prod_pair]
    rfl
  simp_rw [fib]
  simp only [mean, ← mul_sum, sum_add_distrib, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [show (∑ i : Fin (n+1), meanExp i.rev) = ∑ i : Fin (n+1), meanExp i from
    Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => meanExp i), sum_fin_eq_sum_range]
  have e : (∑ i ∈ range (n+1), if _ : i < n+1 then meanExp i else 0) =
      ∑ i ∈ range (n+1), meanExp i := sum_congr rfl fun i hi => dif_pos (mem_range.mp hi)
  rw [e]
  ring

theorem meanExp_bound (n : ℕ) : meanExp n ≤ ((n+3).choose 3 : ℝ) / 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [meanExp, show expHeight 0 = fun _ => 0 from funext expHeight_zero, mean_const]
      norm_num
    | 1 =>
      rw [meanExp, show expHeight 1 = fun _ => 1 from funext expHeight_one, mean_const]
      norm_num
    | n+2 =>
      have h := meanExp_step (n+1) (by omega)
      push_cast at h
      refine h.trans ?_
      calc
        _ ≤ 4 / (n+1+1 : ℝ) * ∑ i ∈ range (n+1+1), ((i+3).choose 3 : ℝ) / 4 := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => ih i (mem_range.mp hi)))
          positivity
        _ = ((n+2+3).choose 3 : ℝ) / 4 := by
          rw [← sum_div, ← Nat.cast_sum, hockey_stick]
          have hh := Nat.choose_mul (n := n+2+3) (k := 4) (s := 3) (by omega) (by decide)
          norm_num only [show (4 : ℕ).choose 3 = 4 by decide, show 4 - 3 = (1 : ℕ) by decide,
            Nat.choose_one_right, Nat.add_sub_cancel] at hh
          have e : (((n+2+3).choose 4 : ℕ) : ℝ) * 4 =
              ((n+2+3).choose 3 : ℝ) * ((n:ℝ)+2) := by exact_mod_cast hh
          have hp : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
          field_simp [hp]
          linarith

/-- Exercise 12.4-4. The exponential function of height used in Jensen's
inequality is convex on the entire real line. -/
theorem convex_two_pow : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (Real.log 2 * x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := convexOn_exp.2 (Set.mem_univ (Real.log 2*x))
    (Set.mem_univ (Real.log 2*y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show Real.log 2 * (a*x + b*y) = a*(Real.log 2*x) + b*(Real.log 2*y) by ring]
  exact h

end CLRS.SearchTrees.RandomHeight
