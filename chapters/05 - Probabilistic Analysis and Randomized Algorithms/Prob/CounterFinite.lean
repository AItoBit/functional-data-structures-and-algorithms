import Prob.Counter

/-! # The finite-register qualification in Problem 5-1

An error handler receives the number of unperformed increments, including
the one that detected overflow. Stopping at the error lets us evaluate
the retained count, the overflow probability and the expected shortfall
in a common model. -/
namespace CLRS.Prob.Counter
noncomputable section

def limit (b : ℕ) := 2^b - 1

/-- A terminal payoff and an overflow payoff define an observable of the
b-bit process. The initial register is zero. -/
def finite (b : ℕ) (r : Scale) (done : Scale) (error : ℕ → Scale) : ℕ → Scale
  | 0 => done
  | n+1 => fun i =>
    if i < limit b then step r i (finite b r done error n) else error (n+1) i

variable {b n i : ℕ} {r : Scale}

theorem finite_safe (r done : Scale) (error : ℕ → Scale) (hs : i+n ≤ limit b) :
    finite b r done error n i = run r done n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [finite, if_pos (show i < limit b by omega), run]
    unfold step
    rw [ih (i:=i+1) (by omega), ih (i:=i) (by omega)]

def retained (b : ℕ) (r : Scale) := finite b r r (fun _ => r)
def risk (b : ℕ) (r : Scale) := finite b r (fun _ => 0) (fun _ _ => 1)
def loss (b : ℕ) (r : Scale) := finite b r (fun _ => 0) (fun k _ => k)

theorem safe_expected (hr : Valid r) (hs : n ≤ limit b) : retained b r n 0 = n := by
  rw [retained, finite_safe r _ _ (by simpa using hs : 0+n ≤ limit b), unbiased hr]

theorem safe_variance_100 (hs : n ≤ limit b) :
    finite b (linear 100) (fun j => (linear 100 j)^2) (fun _ j => (linear 100 j)^2) n 0 -
      (retained b (linear 100) n 0)^2 = 99*n := by
  have h : 0+n ≤ limit b := by simpa
  rw [retained, finite_safe _ _ _ h, finite_safe _ _ _ h]
  exact variance_100 n

/-- Each increment missed on overflow costs exactly one in expectation. -/
theorem accounting (hr : Valid r) (b n i : ℕ) :
    retained b r n i + loss b r n i = r i + n := by
  unfold retained loss
  induction n generalizing i with
  | zero => simp [finite]
  | succ n ih =>
    by_cases h : i < limit b
    · simp only [finite, if_pos h, step, Nat.cast_add, Nat.cast_one]
      have hd := drift hr i
      unfold step at hd
      linear_combination advance r i * ih (i+1) + (1 - advance r i) * ih i + hd
    · simp [finite, h]

theorem risk_bounds (hr : Valid r) (b n i : ℕ) :
    0 ≤ risk b r n i ∧ risk b r n i ≤ 1 ∧
      risk b r n i ≤ loss b r n i ∧ loss b r n i ≤ n * risk b r n i := by
  unfold risk loss
  induction n generalizing i with
  | zero => simp [finite]
  | succ n ih =>
    by_cases h : i < limit b
    · simp only [finite, if_pos h, step, Nat.cast_add, Nat.cast_one]
      obtain ⟨hp,_,hq,_⟩ := chances hr i
      obtain ⟨a,c,d,e⟩ := ih (i+1)
      obtain ⟨a',c',d',e'⟩ := ih i
      have blend {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
          advance r i*x + (1 - advance r i)*y ≤ advance r i*u + (1 - advance r i)*v :=
        add_le_add (mul_le_mul_of_nonneg_left hx hp.le) (mul_le_mul_of_nonneg_left hy hq)
      have lo := add_nonneg (mul_nonneg hp.le a) (mul_nonneg hq a')
      refine ⟨lo, by simpa using blend c c', blend d d', (blend e e').trans ?_⟩
      linear_combination lo
    · simp [finite, h]

/-- At most n times the overflow probability is lost. If that probability
is merely small and positive, the expected display is strictly below n. -/
theorem finite_bias (hr : Valid r) (b n : ℕ) :
    risk b r n 0 ≤ n - retained b r n 0 ∧ n - retained b r n 0 ≤ n * risk b r n 0 := by
  have he := accounting hr b n 0
  rw [hr.start, zero_add] at he
  rw [show (n:ℝ) - retained b r n 0 = loss b r n 0 by linarith]
  exact (risk_bounds hr b n 0).2.2

theorem unbiased_iff (hr : Valid r) (b n : ℕ) :
    retained b r n 0 = n ↔ risk b r n 0 = 0 := by
  obtain ⟨a,c⟩ := finite_bias hr b n
  constructor
  · intro h
    linarith [(risk_bounds hr b n 0).1]
  · intro h
    rw [h, mul_zero] at c
    linarith

/-- With one bit and two increments the risk can be arbitrarily small
but positive. For spacing d it is exactly 1/d. -/
theorem one_bit {d : ℝ} (hd : 1 ≤ d) :
    risk 1 (linear d) 2 0 = 1/d ∧ retained 1 (linear d) 2 0 = 2 - 1/d ∧
    retained 1 (linear d) 2 0 < 2 := by
  have hl : loss 1 (linear d) 2 0 = 1/d := by
    norm_num [loss, finite, step, advance, linear, limit]
  have hr : risk 1 (linear d) 2 0 = 1/d := by
    norm_num [risk, finite, step, advance, linear, limit]
  have he := accounting (valid_linear hd) 1 2 0
  rw [hl, (valid_linear hd).start, Nat.cast_ofNat] at he
  exact ⟨hr, by linarith, by linarith [one_div_pos.mpr (zero_lt_one.trans_le hd)]⟩

end
end CLRS.Prob.Counter
