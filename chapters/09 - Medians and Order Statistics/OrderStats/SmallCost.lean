import Mathlib.Tactic.Ring
import OrderStats.Small
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The finite halving recurrence and its solutions -/
namespace CLRS.OrderStats.Small
open Packet

variable {β : Type*} [LinearOrder β]

def bound (T : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if i = 0 ∨ n ≤ 2*i then T n
  else n/2 + bound T i ((n+1)/2) + T (2*i)
termination_by n
decreasing_by omega

theorem bound_stop (T : ℕ → ℕ) {i n : ℕ} (h : n ≤ 2*i) :
    bound T i n = T n := by rw [bound,if_pos (Or.inr h)]

theorem bound_step (T : ℕ → ℕ) {i n : ℕ} (hi : 0 < i) (h : 2*i < n) :
    bound T i n = n/2 + bound T i ((n+1)/2) + T (2*i) := by
  rw [bound,if_neg (by omega)]

theorem run_cost (cut : List (Packet β) → ℕ → Option (Cut (Packet β)))
    (T : ℕ → ℕ) (mono : Monotone T) (law : ∀ (xs : List (Packet β)) (i : ℕ), 0 < i → i ≤ xs.length →
      ∃ c, cut xs i = some c ∧ c.Valid key i xs)
    {i : ℕ} {xs : List (Packet β)} (hi : 0 < i) :
    xs.length - 2*i ≤ (run cut T i xs).2 ∧
      (run cut T i xs).2 ≤ bound T i xs.length := by
  by_cases hb : xs.length ≤ 2*i
  · rw [bound_stop T hb,run,if_pos (Or.inr hb)]
    exact ⟨by omega,le_rfl⟩
  · have hs : i ≤ (group xs).length := by rw [group_length]; omega
    obtain ⟨c,e,h⟩ := run_valid cut T law hi hs
    obtain ⟨lb,ub⟩ := run_cost cut T mono law (xs:=group xs) hi
    rw [bound_step T hi (by omega),run,if_neg (by omega)]
    dsimp only
    rw [e]
    dsimp only
    rw [group_length] at lb ub
    have hc := mono (keep_bound h).2
    exact ⟨by omega,by omega⟩
termination_by xs.length
decreasing_by rw [group_length]; omega

theorem scaled_bound (T : ℕ → ℕ) (mono : Monotone T) {i : ℕ} (hi : 0 < i)
    (k n : ℕ) (hn : n ≤ (2*i)*2^k) :
    bound T i n ≤ n + (k+1)*T (2*i) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hn
    rw [bound_stop T hn]
    simpa using (mono hn).trans (Nat.le_add_left _ _)
  | succ k ih =>
    by_cases h : n ≤ 2*i
    · rw [bound_stop T h]
      have m := Nat.mul_le_mul_right (T (2*i)) (show 1 ≤ k+1+1 by omega)
      exact (mono h).trans ((by simpa using m : T (2*i) ≤ (k+1+1)*T (2*i)).trans
        (Nat.le_add_left _ _))
    · have h' : (n+1)/2 ≤ (2*i)*2^k := by
        rw [Nat.pow_succ,← Nat.mul_assoc] at hn
        omega
      have u := ih _ h'
      rw [bound_step T hi (by omega),show k+1+1 = (k+1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega

/-- Ceiling version of the number of powers-of-two scales from n to 2i. -/
def ratio (i n : ℕ) := (n + 2*i - 1)/(2*i)

theorem ratio_cover {i : ℕ} (hi : 0 < i) (n : ℕ) : n ≤ (2*i) * ratio i n := by
  have p : 0 < 2*i := by omega
  have m := Nat.mod_add_div (n+2*i-1) (2*i)
  have l := Nat.mod_lt (n+2*i-1) p
  unfold ratio
  omega

theorem overhead (T : ℕ → ℕ) (mono : Monotone T) {i : ℕ} (hi : 0 < i) (n : ℕ) :
    bound T i n ≤ n + (Nat.clog 2 (ratio i n)+1)*T (2*i) :=
  scaled_bound T mono hi _ _ ((ratio_cover hi n).trans
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)))

theorem ratio_scale {i n k : ℕ} (hi : 0 < i) (hn : n ≤ i*k) :
    ratio i n ≤ k := by
  unfold ratio
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*i)).mpr
  change n+2*i-1 < (k+1)*(2*i)
  rw [show (k+1)*(2*i) = (i*k)+(i*k)+2*i by ring]
  omega

/-- Fixed rank specialization, including i=1. -/
theorem fixed_rank (T : ℕ → ℕ) (mono : Monotone T) {i : ℕ} (hi : 0 < i) (n : ℕ) :
    bound T i n ≤ n + (Nat.clog 2 n+1)*T (2*i) := by
  have h := overhead T mono hi n
  have r := ratio_scale (i:=i) (n:=n) (k:=n) hi (by
    have := Nat.mul_le_mul_right n (show 1 ≤ i by omega)
    simpa using this)
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.clog_mono_right 2 r) 1)) _)

/-- If n=i*k, the overhead grows with log k and the selector budget
at size 2i, rather than with log n. -/
theorem proportional (T : ℕ → ℕ) (mono : Monotone T) {i : ℕ} (hi : 0 < i) (k : ℕ) :
    bound T i (i*k) ≤ i*k + (Nat.clog 2 k+1)*T (2*i) := by
  have h := overhead T mono hi (i*k)
  have r := ratio_scale hi (n:=i*k) (k:=k) le_rfl
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.clog_mono_right 2 r) 1)) _)

/-- Finite error bounds on both sides of the linear term in Problem 9-3(b).
For any worst-case selector budget, n-1 comparisons are needed to
select the minimum. The extra one accommodates this convention. -/
theorem work_deviation (cut : List (Packet β) → ℕ → Option (Cut (Packet β)))
    (T : ℕ → ℕ) (mono : Monotone T) (minCost : ∀ n, n-1 ≤ T n)
    (law : ∀ (xs : List (Packet β)) (i : ℕ), 0 < i → i ≤ xs.length →
      ∃ c, cut xs i = some c ∧ c.Valid key i xs)
    {i : ℕ} {xs : List (Packet β)} (hi : 0 < i) :
    xs.length ≤ (run cut T i xs).2 + (T (2*i)+1) ∧
    (run cut T i xs).2 ≤ xs.length + (Nat.clog 2 (ratio i xs.length)+1)*T (2*i) := by
  obtain ⟨l,u⟩ := run_cost cut T mono law (xs:=xs) hi
  have E := minCost (2*i)
  exact ⟨by omega,u.trans (overhead T mono hi _)⟩

end CLRS.OrderStats.Small
