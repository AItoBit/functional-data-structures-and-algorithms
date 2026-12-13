import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Fib.Basic

/-! # Problem 5-1. Morris probabilistic counting

The expectation transformer integrates the two branches of each increment.
All horizons are finite. The second model reports overflow and retains
the final register value when no further increment is possible. -/

namespace CLRS.Prob.Counter
noncomputable section

abbrev Scale := ℕ → ℝ

/-- The gap condition is needed for the reciprocal to be a probability.
It follows from strict increase when the displayed counts are integral. -/
structure Valid (r : Scale) : Prop where
  start : r 0 = 0
  gap : ∀ i, 1 ≤ r (i+1) - r i

variable {r : Scale}

theorem integral_valid (s : ℕ → ℕ) (hz : s 0 = 0) (hs : StrictMono s) :
    Valid (fun i => (s i : ℝ)) := by
  refine ⟨by simp [hz], fun i => ?_⟩
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast (show s i + 1 ≤ s (i+1) from hs (Nat.lt_succ_self _))

def advance (r : Scale) (i : ℕ) : ℝ := 1 / (r (i+1) - r i)

theorem chances (hr : Valid r) (i : ℕ) :
    0 < advance r i ∧ advance r i ≤ 1 ∧ 0 ≤ 1 - advance r i ∧
    advance r i + (1 - advance r i) = 1 := by
  have hp := zero_lt_one.trans_le (hr.gap i)
  have he : advance r i ≤ 1 := (div_le_one hp).mpr (hr.gap i)
  exact ⟨one_div_pos.mpr hp, he, sub_nonneg.mpr he, by ring⟩

/-- Conditional expectation of the future payoff at register i. -/
def step (r : Scale) (i : ℕ) (g : Scale) : ℝ :=
  advance r i * g (i+1) + (1 - advance r i) * g i

def run (r g : Scale) : ℕ → Scale
  | 0 => g
  | n+1 => fun i => step r i (run r g n)

theorem run_const (r : Scale) (c : ℝ) (n i : ℕ) :
    run r (fun _ => c) n i = c := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [run, step, ih]; ring

theorem run_nonneg (hr : Valid r) {g : Scale} (hg : ∀ i, 0 ≤ g i) (n i : ℕ) :
    0 ≤ run r g n i := by
  induction n generalizing i with
  | zero => exact hg i
  | succ n ih =>
    obtain ⟨hp,_,hq,_⟩ := chances hr i
    exact add_nonneg (mul_nonneg hp.le (ih _)) (mul_nonneg hq (ih _))

theorem drift (hr : Valid r) (i : ℕ) : step r i r = r i + 1 := by
  have h : advance r i * (r (i+1) - r i) = 1 :=
    div_mul_cancel₀ _ (zero_lt_one.trans_le (hr.gap i)).ne'
  unfold step
  linarith

theorem expected_from (hr : Valid r) (n i : ℕ) : run r r n i = r i + n := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    have h := drift hr i
    unfold step at h
    simp only [run, step, ih, Nat.cast_add, Nat.cast_one]
    linarith

/-- Part (a), for the ideal counter without an overflow boundary. -/
theorem unbiased (hr : Valid r) (n : ℕ) : run r r n 0 = n := by
  rw [expected_from hr, hr.start, zero_add]

def linear (d : ℝ) : Scale := fun i => d * i

theorem valid_linear {d : ℝ} (hd : 1 ≤ d) : Valid (linear d) := by
  refine ⟨by simp [linear], fun i => ?_⟩
  simp only [linear, Nat.cast_add, Nat.cast_one]
  linarith

theorem ordinary (i : ℕ) : advance (linear 1) i = 1 := by simp [advance,linear]

theorem valid_exponential : Valid (fun i : ℕ => (2:ℝ)^i - 1) := by
  refine ⟨by simp, fun i => ?_⟩
  rw [pow_succ]
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=i)]

/-- The unshifted Fibonacci scale has zero gap between indices 1 and 2. -/
theorem fibonacci_gap : ¬ Valid (fun i => (Nat.fib i : ℝ)) := by
  intro h
  have := h.gap 1
  norm_num [Nat.fib] at this

theorem valid_fibonacci : Valid (fun i => (Nat.fib (i+2) : ℝ) - 1) := by
  refine ⟨by norm_num [Nat.fib], fun i => ?_⟩
  have hf : 1 ≤ (Nat.fib (i+1):ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.fib (i+1) from Nat.fib_pos.mpr (by omega))
  rw [Nat.fib_add_two, Nat.cast_add]
  linarith

theorem second_moment {d : ℝ} (hd : 1 ≤ d) (n i : ℕ) :
    run (linear d) (fun j => (linear d j)^2) n i =
      (linear d i + n)^2 + (d-1) * n := by
  have hpos := zero_lt_one.trans_le hd
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    have eq : advance (linear d) i = 1 / d := by
      unfold advance linear
      push_cast
      congr 1
      ring
    simp only [run, step, ih, eq]
    simp only [linear, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

def variance (r : Scale) (n : ℕ) : ℝ :=
  run r (fun j => (r j)^2) n 0 - (run r r n 0)^2

/-- Part (b) for every constant spacing d ≥ 1. -/
theorem variance_linear {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    variance (linear d) n = (d-1)*n := by
  rw [variance, second_moment hd, unbiased (valid_linear hd), (valid_linear hd).start]
  ring

theorem variance_100 (n : ℕ) : variance (linear 100) n = 99*n := by
  rw [variance_linear (by norm_num)]
  norm_num

end
end CLRS.Prob.Counter
