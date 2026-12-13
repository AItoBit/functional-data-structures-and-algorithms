import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed-point certificates for the logarithmic cells in CLRS Problem 1-1.
The only computations in the certificates are natural-number arithmetic. -/

namespace CLRS.Role

namespace CapacityLog

private def scale : Nat := 2 ^ 80

private def error : Nat := 65600

private def terms (a b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => terms a b m + (scale * a ^ (m + 1)) / (b ^ (m + 1) * (m + 1))

private theorem div_bounds (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : Nat) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_lt_iff₀ hb').2
    have h := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self (a / b))
    exact_mod_cast h

private theorem terms_bounds (a b m : Nat) (hb : 0 < b) :
    ((terms a b m : Nat) : ℝ) ≤
      (scale : ℝ) * ∑ i ∈ Finset.range m, ((a : ℝ) / b) ^ (i + 1) / ((i : ℝ) + 1) ∧
    (scale : ℝ) * ∑ i ∈ Finset.range m, ((a : ℝ) / b) ^ (i + 1) / ((i : ℝ) + 1) ≤
      ((terms a b m : Nat) : ℝ) + m := by
  induction m with
  | zero => simp [terms]
  | succ m ih =>
    have hd : 0 < b ^ (m + 1) * (m + 1) := Nat.mul_pos (Nat.pow_pos hb) (Nat.succ_pos m)
    have hterm := div_bounds (scale * a ^ (m + 1)) (b ^ (m + 1) * (m + 1)) hd
    have hform : ((↑(scale * a ^ (m + 1)) : ℝ) / ↑(b ^ (m + 1) * (m + 1))) =
        (scale : ℝ) * (((a : ℝ) / b) ^ (m + 1) / ((m : ℝ) + 1)) := by
      push_cast
      rw [div_pow, div_div, mul_div_assoc]
    rw [hform] at hterm
    simp only [terms, Nat.cast_add, Nat.cast_succ, Finset.sum_range_succ]
    constructor <;> rw [mul_add (scale : ℝ)] <;> linarith only [ih.1, ih.2, hterm.1, hterm.2]

private theorem terms_log_bounds (a b : Nat) (hab : 2 * a ≤ b) (hb : 0 < b) :
    (terms a b 64 : ℝ) ≤ (scale : ℝ) * (-Real.log (1 - (a : ℝ) / b)) + error ∧
    (scale : ℝ) * (-Real.log (1 - (a : ℝ) / b)) ≤ (terms a b 64 : ℝ) + error := by
  let x := (a : ℝ) / b
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hxb : x ≤ (1 : ℝ) / 2 := by
    have h₂ : (2 : ℝ) * ↑a ≤ ↑b := by exact_mod_cast hab
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    change (a : ℝ) / b ≤ 1 / 2
    apply (div_le_iff₀ hb').2
    linarith
  have hx1 : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have htail := Real.abs_log_sub_add_sum_range_le hx1 64
  rw [abs_of_nonneg hx0] at htail
  have hpow : x ^ 65 ≤ ((1 : ℝ) / 2) ^ 65 := pow_le_pow_left₀ hx0 hxb _
  have htail' : x ^ 65 / (1 - x) ≤ 1 / (2 : ℝ) ^ 64 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - x)).2
    calc
      x ^ 65 ≤ ((1 : ℝ) / 2) ^ 65 := hpow
      _ = (1 / (2 : ℝ) ^ 64) * (1 / 2) := by norm_num
      _ ≤ (1 / (2 : ℝ) ^ 64) * (1 - x) := by gcongr; linarith
  have hsum := abs_le.mp (htail.trans htail')
  have hspos : (0 : ℝ) ≤ scale := Nat.cast_nonneg scale
  have low := mul_le_mul_of_nonneg_left hsum.1 hspos
  have high := mul_le_mul_of_nonneg_left hsum.2 hspos
  have hterms := terms_bounds a b 64 hb
  change _ ≤ (scale : ℝ) * ∑ i ∈ Finset.range 64, x ^ (i + 1) / ((i : ℝ) + 1) ∧
    (scale : ℝ) * ∑ i ∈ Finset.range 64, x ^ (i + 1) / ((i : ℝ) + 1) ≤
    _ at hterms
  have hscale : (scale : ℝ) * (1 / (2 : ℝ) ^ 64) = 65536 := by norm_num [scale]
  have herr : (error : ℝ) = 65600 := by norm_num [error]
  change (terms a b 64 : ℝ) ≤ (scale : ℝ) * (-Real.log (1 - x)) + error ∧
    (scale : ℝ) * (-Real.log (1 - x)) ≤ (terms a b 64 : ℝ) + error
  rw [herr]
  simp only [mul_add, ← neg_mul] at low high
  rw [hscale] at high
  rw [mul_neg, hscale] at low
  push_cast at hterms
  constructor <;> linarith only [low, high, hterms.1, hterms.2]

/-- Fixed-point approximation of log 2, scaled by a common denominator. -/
private def approxTwo : Nat := terms 1 2 64

private theorem two_bounds :
    (approxTwo : ℝ) ≤ (scale : ℝ) * Real.log 2 + error ∧
    (scale : ℝ) * Real.log 2 ≤ (approxTwo : ℝ) + error := by
  have h := terms_log_bounds 1 2 (by decide) (by decide)
  have he : -Real.log (1 - (1 : ℝ) / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  simp only [Nat.cast_one, Nat.cast_ofNat, he] at h
  exact h

private def approx (n k : Nat) : Nat :=
  k * approxTwo + terms (n - 2 ^ k) n 64

private def slack (k : Nat) : Nat := (k + 1) * error

private theorem log_bounds (n k : Nat) (hn : 0 < n)
    (hpn : 2 ^ k ≤ n) (hn₂ : n < 2 * 2 ^ k) :
    (approx n k : ℝ) ≤ (scale : ℝ) * Real.log n + slack k ∧
    (scale : ℝ) * Real.log n ≤ (approx n k : ℝ) + slack k := by
  let p := 2 ^ k
  have hpn₂ : 2 * (n - p) ≤ n := by omega
  have hterm := terms_log_bounds (n - p) n hpn₂ hn
  have hp0 : 0 < p := Nat.pow_pos (by decide)
  have hb : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp0)
  have hratio : (1 : ℝ) - (↑(n - p) : ℝ) / n = (p : ℝ) / n := by
    rw [Nat.cast_sub hpn]
    field_simp [p]
  have hlog : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
    show Real.log (↑(2 ^ k : Nat)) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hratio, Real.log_div hp hb, hlog] at hterm
  have ha := mul_le_mul_of_nonneg_left two_bounds.1 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hc := mul_le_mul_of_nonneg_left two_bounds.2 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  change ((k * approxTwo + terms (n - p) n 64 : Nat) : ℝ) ≤ (scale : ℝ) * Real.log n +
      ((k + 1) * error : Nat) ∧
    (scale : ℝ) * Real.log n ≤ ((k * approxTwo + terms (n - p) n 64 : Nat) : ℝ) +
      ((k + 1) * error : Nat)
  push_cast
  constructor <;> nlinarith only [hterm.1, hterm.2, ha, hc]

/-- A natural-number certificate for an affordable logarithmic workload. -/
def fits (n k t : Nat) : Prop := n * (approx n k + slack k) ≤ t * (approxTwo - error)

/-- A natural-number certificate for a logarithmic workload exceeding its budget. -/
def exceeds (n k t : Nat) : Prop := t * (approxTwo + error) < n * (approx n k - slack k)

instance (n k t : Nat) : Decidable (fits n k t) := inferInstanceAs (Decidable (_ ≤ _))
instance (n k t : Nat) : Decidable (exceeds n k t) := inferInstanceAs (Decidable (_ < _))

private theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

theorem fits_sound (n k t : Nat) (hn : 0 < n)
    (hpn : 2 ^ k ≤ n) (hn₂ : n < 2 * 2 ^ k) (h : fits n k t) :
    (n : ℝ) * Real.log n / Real.log 2 ≤ t := by
  have h₀ : error ≤ approxTwo := by decide
  unfold fits at h
  have hc : (n : ℝ) * ((approx n k : ℝ) + slack k) ≤ (t : ℝ) * ((approxTwo : ℝ) - error) := by
    exact_mod_cast h
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply (div_le_iff₀ hp).2
  apply (mul_le_mul_iff_of_pos_right scale_pos).1
  calc
    (n : ℝ) * Real.log n * scale = (n : ℝ) * (scale * Real.log n) := by ring
    _ ≤ (n : ℝ) * ((approx n k : ℝ) + slack k) :=
      mul_le_mul_of_nonneg_left (log_bounds n k hn hpn hn₂).2 (Nat.cast_nonneg _)
    _ ≤ (t : ℝ) * ((approxTwo : ℝ) - error) := hc
    _ ≤ (t : ℝ) * (scale * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [two_bounds.1]) (Nat.cast_nonneg _)
    _ = (t : ℝ) * Real.log 2 * scale := by ring

theorem exceeds_sound (n k t : Nat) (hn : 0 < n)
    (hpn : 2 ^ k ≤ n) (hn₂ : n < 2 * 2 ^ k) (h : exceeds n k t) :
    (t : ℝ) < (n : ℝ) * Real.log n / Real.log 2 := by
  unfold exceeds at h
  have hs : slack k ≤ approx n k := by
    by_contra! hneg
    rw [Nat.sub_eq_zero_of_le hneg.le, Nat.mul_zero] at h
    exact (Nat.not_lt_zero _ h)
  have hc : (t : ℝ) * ((approxTwo : ℝ) + error) < (n : ℝ) * ((approx n k : ℝ) - slack k) := by
    exact_mod_cast h
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  apply (mul_lt_mul_iff_of_pos_right scale_pos).1
  calc
    (t : ℝ) * Real.log 2 * scale = (t : ℝ) * (scale * Real.log 2) := by ring
    _ ≤ (t : ℝ) * ((approxTwo : ℝ) + error) :=
      mul_le_mul_of_nonneg_left two_bounds.2 (Nat.cast_nonneg _)
    _ < (n : ℝ) * ((approx n k : ℝ) - slack k) := hc
    _ ≤ (n : ℝ) * (scale * Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith only [(log_bounds n k hn hpn hn₂).1]) (Nat.cast_nonneg _)
    _ = (n : ℝ) * Real.log n * scale := by ring

end CapacityLog
end CLRS.Role
