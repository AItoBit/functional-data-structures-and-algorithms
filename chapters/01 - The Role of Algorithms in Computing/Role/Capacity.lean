import Role.CapacityLog
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic

/-! CLRS Chapter 1 · Problem 1-1, Comparison of running times. -/

namespace CLRS.Role

inductive Budget where
  | second | minute | hour | day | month | year | century
  deriving DecidableEq, Repr

/-- Microseconds per interval, taking a month to be 30 days and a year 365 days. -/
def Budget.microseconds : Budget → Nat
  | .second => 1_000_000
  | .minute => 60_000_000
  | .hour => 3_600_000_000
  | .day => 86_400_000_000
  | .month => 30 * 86_400_000_000
  | .year => 365 * 86_400_000_000
  | .century => 100 * 365 * 86_400_000_000

inductive Growth where
  | logarithmic | squareRoot | linear | linearithmic | quadratic | cubic | exponential | factorial
  deriving DecidableEq, Repr

/-- The running-time models of the table, measured in microseconds. -/
noncomputable def Growth.time (g : Growth) (n : Nat) : ℝ :=
  match g with
  | .logarithmic => Real.log n / Real.log 2
  | .squareRoot => Real.sqrt n
  | .linear => n
  | .linearithmic => (n : ℝ) * Real.log n / Real.log 2
  | .quadratic => (n ^ 2 : Nat)
  | .cubic => (n ^ 3 : Nat)
  | .exponential => (2 ^ n : Nat)
  | .factorial => n.factorial

private def linearithmicSize : Budget → Nat
  | .second => 62_746
  | .minute => 2_801_417
  | .hour => 133_378_058
  | .day => 2_755_147_513
  | .month => 71_870_856_404
  | .year => 797_633_893_349
  | .century => 68_610_956_750_570

/-- The shared binary exponent for each linearithmic boundary and its successor. -/
private def linearithmicScale : Budget → Nat
  | .second => 15
  | .minute => 21
  | .hour => 26
  | .day => 31
  | .month => 36
  | .year => 39
  | .century => 45

private def quadraticSize : Budget → Nat
  | .second => 1_000
  | .minute => 7_745
  | .hour => 60_000
  | .day => 293_938
  | .month => 1_609_968
  | .year => 5_615_692
  | .century => 56_156_922

private def cubicSize : Budget → Nat
  | .second => 100
  | .minute => 391
  | .hour => 1_532
  | .day => 4_420
  | .month => 13_736
  | .year => 31_593
  | .century => 146_645

private def exponentialSize : Budget → Nat
  | .second => 19
  | .minute => 25
  | .hour => 31
  | .day => 36
  | .month => 41
  | .year => 44
  | .century => 51

private def factorialSize : Budget → Nat
  | .second => 9
  | .minute => 11
  | .hour => 12
  | .day => 13
  | .month => 15
  | .year => 16
  | .century => 17

/-- Exact largest positive input size for the chosen row and column. The
logarithmic row is represented by its power-of-two expression. -/
def capacity (g : Growth) (b : Budget) : Nat :=
  match g with
  | .logarithmic => 2 ^ b.microseconds
  | .squareRoot => b.microseconds ^ 2
  | .linear => b.microseconds
  | .linearithmic => linearithmicSize b
  | .quadratic => quadraticSize b
  | .cubic => cubicSize b
  | .exponential => exponentialSize b
  | .factorial => factorialSize b

def IsCapacity (g : Growth) (t n : Nat) : Prop :=
  0 < n ∧ g.time n ≤ t ∧ ∀ m : Nat, 0 < m → g.time m ≤ t → m ≤ n

private theorem log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem time_monotone (g : Growth) {n m : Nat} (hn : 0 < n) (hnm : n ≤ m) :
    g.time n ≤ g.time m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hlog := Real.log_le_log hn' hnm'
  cases g with
  | logarithmic => exact div_le_div_of_nonneg_right hlog log_two_pos.le
  | squareRoot => exact Real.sqrt_le_sqrt hnm'
  | linear => exact hnm'
  | linearithmic =>
    change (n : ℝ) * Real.log n / Real.log 2 ≤ (m : ℝ) * Real.log m / Real.log 2
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right
      (mul_le_mul hnm' hlog hlogn (Nat.cast_nonneg _)) log_two_pos.le
  | quadratic =>
    change ((n ^ 2 : Nat) : ℝ) ≤ ((m ^ 2 : Nat) : ℝ)
    exact_mod_cast Nat.pow_le_pow_left hnm 2
  | cubic =>
    change ((n ^ 3 : Nat) : ℝ) ≤ ((m ^ 3 : Nat) : ℝ)
    exact_mod_cast Nat.pow_le_pow_left hnm 3
  | exponential =>
    change ((2 ^ n : Nat) : ℝ) ≤ ((2 ^ m : Nat) : ℝ)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hnm
  | factorial =>
    change (n.factorial : ℝ) ≤ (m.factorial : ℝ)
    exact_mod_cast Nat.factorial_le hnm

private theorem isCapacity_of_adjacent (g : Growth) {t n : Nat} (hn : 0 < n)
    (hfit : g.time n ≤ t) (hnext : (t : ℝ) < g.time (n + 1)) : IsCapacity g t n := by
  refine ⟨hn, hfit, ?_⟩
  intro m hm hfit'
  by_contra! h
  exact (not_lt_of_ge hfit') (hnext.trans_le (time_monotone g (Nat.succ_pos n) (Nat.succ_le_of_lt h)))

private theorem isCapacity_logarithmic (t : Nat) : IsCapacity .logarithmic t (2 ^ t) := by
  have hpow : 0 < (2 ^ t : Nat) := Nat.pow_pos (by decide)
  have hz : (0 : ℝ) < ↑(2 ^ t : Nat) := by exact_mod_cast hpow
  have heq : Growth.logarithmic.time (2 ^ t) = t := by
    change Real.log (↑(2 ^ t : Nat)) / Real.log 2 = t
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']
  refine ⟨hpow, heq.le, ?_⟩
  intro m hm hfit
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  change Real.log (m : ℝ) / Real.log 2 ≤ (t : ℝ) at hfit
  have h := (div_le_iff₀ log_two_pos).1 hfit
  have hpowlog : Real.log (↑(2 ^ t : Nat)) = (t : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [← hpowlog] at h
  exact_mod_cast (Real.log_le_log_iff hm' hz).mp h

private theorem isCapacity_squareRoot (t : Nat) (ht : 0 < t) :
    IsCapacity .squareRoot t (t ^ 2) := by
  refine ⟨Nat.pow_pos ht, ?_, ?_⟩
  · change Real.sqrt (↑(t ^ 2 : Nat)) ≤ t
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  · intro m hm hfit
    change Real.sqrt (m : ℝ) ≤ t at hfit
    exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg t)).1 hfit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Every entry of Problem 1-1 has the stated running time and is maximal. -/
theorem capacity_spec (g : Growth) (b : Budget) :
    IsCapacity g b.microseconds (capacity g b) := by
  cases g with
  | logarithmic => exact isCapacity_logarithmic _
  | squareRoot => exact isCapacity_squareRoot _ (by cases b <;> decide)
  | linear =>
    change IsCapacity .linear b.microseconds b.microseconds
    exact ⟨by cases b <;> decide, le_rfl, fun m _ h => by
      change (m : ℝ) ≤ (b.microseconds : ℝ) at h
      exact_mod_cast h⟩
  | linearithmic =>
    change IsCapacity .linearithmic b.microseconds (linearithmicSize b)
    have hpos : 0 < linearithmicSize b := by cases b <;> decide
    have hlow : 2 ^ linearithmicScale b ≤ linearithmicSize b := by cases b <;> decide
    have hupp : linearithmicSize b + 1 < 2 * 2 ^ linearithmicScale b := by cases b <;> decide
    have hfit : CapacityLog.fits (linearithmicSize b) (linearithmicScale b) b.microseconds := by
      cases b <;> decide
    have hno : CapacityLog.exceeds (linearithmicSize b + 1) (linearithmicScale b)
        b.microseconds := by
      cases b <;> decide
    exact isCapacity_of_adjacent .linearithmic hpos
      (CapacityLog.fits_sound _ _ _ hpos hlow (lt_of_le_of_lt (Nat.le_succ _) hupp) hfit)
      (CapacityLog.exceeds_sound _ _ _ (Nat.succ_pos _) (hlow.trans (Nat.le_succ _)) hupp hno)
  | quadratic =>
    change IsCapacity .quadratic b.microseconds (quadraticSize b)
    apply isCapacity_of_adjacent .quadratic (by cases b <;> decide)
    · change ((quadraticSize b ^ 2 : Nat) : ℝ) ≤ b.microseconds
      exact_mod_cast (show quadraticSize b ^ 2 ≤ b.microseconds by cases b <;> decide)
    · change (b.microseconds : ℝ) < ((quadraticSize b + 1) ^ 2 : Nat)
      exact_mod_cast (show b.microseconds < (quadraticSize b + 1) ^ 2 by cases b <;> decide)
  | cubic =>
    change IsCapacity .cubic b.microseconds (cubicSize b)
    apply isCapacity_of_adjacent .cubic (by cases b <;> decide)
    · change ((cubicSize b ^ 3 : Nat) : ℝ) ≤ b.microseconds
      exact_mod_cast (show cubicSize b ^ 3 ≤ b.microseconds by cases b <;> decide)
    · change (b.microseconds : ℝ) < ((cubicSize b + 1) ^ 3 : Nat)
      exact_mod_cast (show b.microseconds < (cubicSize b + 1) ^ 3 by cases b <;> decide)
  | exponential =>
    change IsCapacity .exponential b.microseconds (exponentialSize b)
    apply isCapacity_of_adjacent .exponential (by cases b <;> decide)
    · change ((2 ^ exponentialSize b : Nat) : ℝ) ≤ b.microseconds
      exact_mod_cast (show 2 ^ exponentialSize b ≤ b.microseconds by cases b <;> decide)
    · change (b.microseconds : ℝ) < (2 ^ (exponentialSize b + 1) : Nat)
      exact_mod_cast (show b.microseconds < 2 ^ (exponentialSize b + 1) by cases b <;> decide)
  | factorial =>
    change IsCapacity .factorial b.microseconds (factorialSize b)
    apply isCapacity_of_adjacent .factorial (by cases b <;> decide)
    · change ((factorialSize b).factorial : ℝ) ≤ b.microseconds
      exact_mod_cast (show (factorialSize b).factorial ≤ b.microseconds by cases b <;> decide)
    · change (b.microseconds : ℝ) < (factorialSize b + 1).factorial
      exact_mod_cast (show b.microseconds < (factorialSize b + 1).factorial by cases b <;> decide)

end CLRS.Role
