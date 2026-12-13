import VEB.ProtoWork

namespace CLRS.VEB.Proto.Quarter

/-- Exercise 20.2-8 splits the key length in a 1:3 ratio, rounding so
both parts are positive whenever the key contains at least two bits. -/
def short (b : ℕ) := max 1 (b/4)
def long (b : ℕ) := b-short b

theorem short_pos (b : ℕ) : 0 < short b := by unfold short; omega

theorem split_bounds {b : ℕ} (h : 1 < b) :
    0 < short b ∧ short b < b ∧ 0 < long b ∧ long b < b ∧ short b+long b=b := by
  unfold long short
  omega

theorem short_le_long {b : ℕ} (h : 1 < b) : short b ≤ long b := by
  unfold long short
  omega

/-- Each child reduces the bit length by at least a factor of 7/8. -/
theorem shrinks {b q : ℕ} (h : 1 < b) (hq : q ≤ long b) :
    8*q ≤ 7*b := by
  unfold long short at hq
  omega

def depth (b : ℕ) : ℕ :=
  if h : 1 < b then 1 + max (depth (short b)) (depth (long b)) else 1
termination_by b
decreasing_by exact (split_bounds h).2.1; exact (split_bounds h).2.2.2.1

theorem depth_pos (b : ℕ) : 0 < depth b := by
  rw [depth]
  split <;> omega

theorem depth_geometric (b : ℕ) (hb : 0 < b) :
    8^(depth b-1) ≤ 7^(depth b-1)*b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [depth]
    split
    · rename_i h
      obtain ⟨sp,sl,lp,ll,_⟩ := split_bounds h
      let q := if depth (short b) ≤ depth (long b) then long b else short b
      have ql : q < b := by dsimp [q]; split <;> assumption
      have qp : 0 < q := by dsimp [q]; split <;> assumption
      have hq : q ≤ long b := by dsimp [q]; split; exact Nat.le_refl _; exact short_le_long h
      have hdepth : max (depth (short b)) (depth (long b)) = depth q := by
        dsimp [q]
        split
        · rw [max_eq_right (by assumption)]
        · rw [max_eq_left (by omega)]
      rw [hdepth]
      have hp := depth_pos q
      rw [show 1+depth q-1 = depth q by omega,
          show depth q = (depth q-1)+1 by omega, pow_succ, pow_succ]
      have hs := shrinks h hq
      have ge := ih q ql qp
      have mul := Nat.mul_le_mul_right 8 ge
      have mul' := Nat.mul_le_mul_left (7^(depth q-1)) hs
      calc
        _ ≤ (7^(depth q-1)*q)*8 := mul
        _ = 7^(depth q-1)*(8*q) := by ac_rfl
        _ ≤ 7^(depth q-1)*(7*b) := mul'
        _ = _ := by rw [Nat.mul_assoc]
    · simpa using hb


theorem power_compare (n : ℕ) : 2^(n/6)*7^n ≤ 8^n := by
  let k := n/6
  let r := n%6
  have en : n = 6*k+r := by dsimp [k,r]; omega
  have p := Nat.pow_le_pow_left (by decide : 2*7^6 ≤ (8:ℕ)^6) k
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at p
  have rem := Nat.pow_le_pow_left (by decide : (7:ℕ) ≤ 8) r
  calc
    _ = (2^k*7^(6*k))*7^r := by
      conv_lhs => arg 2; rw [en,Nat.pow_add]
      rw [Nat.mul_assoc]
    _ ≤ 8^(6*k)*8^r := Nat.mul_le_mul p rem
    _ = _ := by rw [← Nat.pow_add, ← en]

theorem depth_log (b : ℕ) (hb : 0 < b) : depth b ≤ 6*(Nat.log 2 b+1) := by
  have geo := depth_geometric b hb
  have pc := power_compare (depth b-1)
  rw [Nat.mul_comm] at geo
  have ex := Nat.le_of_mul_le_mul_right (pc.trans geo) (Nat.pow_pos (by decide))
  have lg := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) ex
  have h := depth_pos b
  omega

/-- Extrema and counted updates have a two-child recursion. -/
def twoBranch (b : ℕ) : ℕ :=
  if h : 1 < b then 1 + twoBranch (short b) + twoBranch (long b) else 1
termination_by b
decreasing_by exact (split_bounds h).2.1; exact (split_bounds h).2.2.2.1

theorem twoBranch_exact (b : ℕ) (hb : 0 < b) : twoBranch b + 1 = 2*b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [twoBranch]
    split
    · rename_i h
      obtain ⟨sp, sl, lp, ll, sum⟩ := split_bounds h
      have es := ih (short b) sl sp
      have el := ih (long b) ll lp
      omega
    · omega

/-- The neighbor recurrence pays one extra extremum in the long
cluster in addition to the two recursive searches. -/
def neighborBudget (b : ℕ) : ℕ :=
  if h : 1 < b then
    1 + neighborBudget (short b) + neighborBudget (long b) + twoBranch (long b)
  else 1
termination_by b
decreasing_by exact (split_bounds h).2.1; exact (split_bounds h).2.2.2.1

theorem neighborBudget_bound (b : ℕ) (hb : 0 < b) :
    neighborBudget b ≤ 2*b*depth b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [neighborBudget,depth]
    split
    · rename_i h

      obtain ⟨sp, sl, lp, ll, sum⟩ := split_bounds h
      let md := max (depth (short b)) (depth (long b))
      have es := (ih _ sl sp).trans (Nat.mul_le_mul_left (2*short b)
        (Nat.le_max_left (depth (short b)) (depth (long b))))
      have el := (ih _ ll lp).trans (Nat.mul_le_mul_left (2*long b)
        (Nat.le_max_right (depth (short b)) (depth (long b))))
      have q := twoBranch_exact (long b) lp
      change _ ≤ 2*b*(1+md)
      rw [Nat.mul_add,Nat.mul_one]
      have r : 2*short b*md + 2*long b*md = 2*b*md := by rw [← Nat.add_mul,← Nat.mul_add,sum]
      change neighborBudget (short b) ≤ 2*short b*md at es
      change neighborBudget (long b) ≤ 2*long b*md at el
      omega
    · rename_i h

      omega

theorem neighborBudget_log (b : ℕ) (hb : 0 < b) :
    neighborBudget b ≤ 2*b*(6*(Nat.log 2 b+1)) :=
  (neighborBudget_bound b hb).trans (Nat.mul_le_mul_left _ (depth_log b hb))

/-- Scan deletion adds a leaf sweep of the long child to the same
two-branch recursion. The factor two covers the scan's internal visits. -/
def scanEraseBudget (b : ℕ) : ℕ :=
  if h : 1 < b then
    1 + scanEraseBudget (short b) + scanEraseBudget (long b) + 2*2^(long b)
  else 1
termination_by b
decreasing_by exact (split_bounds h).2.1; exact (split_bounds h).2.2.2.1

theorem long_two_less {b q : ℕ} (hb : 10 ≤ b) (hq : q ≤ long b) :
    long q + 2 ≤ long b := by
  unfold long short at *
  omega

theorem scanEraseBudget_bound (b : ℕ) : scanEraseBudget b ≤ 8*2^(long b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases small : b < 10
    · have casesB : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
      rcases casesB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scanEraseBudget,long,short]
    · have large : 10 ≤ b := by omega
      have h : 1 < b := by omega
      have cs : 4*2^(long (short b)) ≤ 2^(long b) := by
        have ec := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (long_two_less large (short_le_long h))
        rw [Nat.pow_add] at ec
        simpa [Nat.mul_comm] using ec
      have cl : 4*2^(long (long b)) ≤ 2^(long b) := by
        have ec := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (long_two_less large (Nat.le_refl _))
        rw [Nat.pow_add] at ec
        simpa [Nat.mul_comm] using ec
      have ds := ih _ (split_bounds h).2.1
      have dl := ih _ (split_bounds h).2.2.2.1
      have p := Nat.two_pow_pos (long b)
      rw [scanEraseBudget,dif_pos h]
      omega

end CLRS.VEB.Proto.Quarter
