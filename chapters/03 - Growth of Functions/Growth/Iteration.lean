import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Functional iteration (§3.2), Exercise 3.2-5 and Problem 3-6.
The stopping condition is tested before taking a step. Thus log at a nonpositive
value is never needed, and an unreachable threshold has no first hit. -/

noncomputable section
namespace CLRS.Growth
open Filter Asymptotics Real

/-- Least hitting time, as a relation to keep the divergent case explicit. -/
def FirstHit (f : ℝ → ℝ) (c x : ℝ) (k : ℕ) : Prop :=
  f^[k] x ≤ c ∧ ∀ j < k, c < f^[j] x

theorem FirstHit.unique {f c x i j} (hi : FirstHit f c x i) (hj : FirstHit f c x j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (not_lt.mpr hi.1 (hj.2 i h)).elim
  · exact h
  · exact (not_lt.mpr hj.1 (hi.2 j h)).elim

theorem FirstHit.step {f c x i} (h : FirstHit f c (f x) i) (hx : c < x) :
    FirstHit f c x (i+1) := by
  refine ⟨by rw [Function.iterate_succ_apply]; exact h.1, ?_⟩
  rintro (_|j) hj
  · exact hx
  · rw [Function.iterate_succ_apply]
    exact h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem FirstHit.of_iff {f c x k} (h : ∀ i : ℕ, f^[i] x ≤ c ↔ k ≤ i) :
    FirstHit f c x k :=
  ⟨(h k).2 le_rfl, fun i hi => lt_of_not_ge (fun hp => (not_le.mpr hi) ((h i).1 hp))⟩

theorem iterate_doubling (k : ℕ) (x : ℝ) :
    (fun z : ℝ => 2 * z)^[k] x = 2^k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring

/-- Tower boundaries of the binary iterated logarithm. -/
def tower2 : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 ^ tower2 k

theorem tower2_strictMono : StrictMono tower2 :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_two_pow_self

private theorem tower2_covers (x : ℝ) : ∃ k, x ≤ (tower2 k : ℝ) :=
  ⟨⌈x⌉₊, (Nat.le_ceil x).trans (Nat.cast_le.mpr (tower2_strictMono.id_le _))⟩

def logStar (x : ℝ) : ℕ := Nat.find (tower2_covers x)

theorem logStar_le_iff {x : ℝ} {k : ℕ} : logStar x ≤ k ↔ x ≤ (tower2 k : ℝ) := by
  constructor
  · intro h
    exact (Nat.find_spec (tower2_covers x)).trans (Nat.cast_le.mpr (tower2_strictMono.monotone h))
  · exact Nat.find_min' (tower2_covers x)

theorem logStar_zero_iff {x : ℝ} : logStar x = 0 ↔ x ≤ 1 := by
  simpa [tower2] using (logStar_le_iff (x := x) (k := 0))

theorem logStar_step {x : ℝ} (hx : 1 < x) :
    logStar x = logStar (logb 2 x) + 1 := by
  apply eq_of_forall_ge_iff
  rintro (_|k)
  · simp [logStar_zero_iff, not_le.mpr hx]
  · rw [Nat.succ_le_succ_iff, logStar_le_iff, logStar_le_iff,
      logb_le_iff_le_rpow (by norm_num) (by linarith), rpow_natCast]
    simp [tower2]

/-- Problem 3-6(b). The tower definition really counts valid logarithm calls. -/
theorem firstHit_lg (x : ℝ) : FirstHit (logb 2) 1 x (logStar x) := by
  suffices ∀ k y, logStar y = k → FirstHit (logb 2) 1 y k from this _ x rfl
  intro k
  induction k with
  | zero => exact fun _ hy => ⟨logStar_zero_iff.mp hy, by simp⟩
  | succ k ih =>
    intro y hy
    have h : 1 < y := lt_of_not_ge fun h => by rw [logStar_zero_iff.mpr h] at hy; omega
    rw [logStar_step h] at hy
    exact (ih _ (Nat.succ.inj hy)).step h

theorem logStar_tower (k : ℕ) : logStar (tower2 k) = k := by
  apply le_antisymm (logStar_le_iff.mpr le_rfl)
  apply tower2_strictMono.le_iff_le.mp
  exact Nat.cast_le (α := ℝ) |>.mp (logStar_le_iff.mp le_rfl)

theorem logStar_examples :
    logStar 2 = 1 ∧ logStar 4 = 2 ∧ logStar 16 = 3 ∧ logStar 65536 = 4 ∧
    logStar ((2 : ℝ) ^ (65536 : ℕ)) = 5 := by
  have a : logStar 2 = 1 := by simpa [tower2] using logStar_tower 1
  have b : logStar 4 = 2 := by simpa [tower2] using logStar_tower 2
  have c : logStar 16 = 3 := by simpa [tower2] using logStar_tower 3
  have d : logStar 65536 = 4 := by simpa [tower2] using logStar_tower 4
  refine ⟨a,b,c,d,?_⟩
  rw [logStar_step (one_lt_pow₀ (by norm_num) (by decide)), logb_pow,
    logb_self_eq_one (by norm_num), mul_one]
  rw [show ((65536 : ℕ) : ℝ) = 65536 by norm_num, d]

theorem tendsto_logStar : Tendsto logStar atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_gt_atTop (tower2 k : ℝ)] with x hx
  exact (lt_of_not_ge (fun h => (not_le.mpr hx) (logStar_le_iff.mp h))).le

private theorem lg_little_id : logb 2 =o[atTop] (id : ℝ → ℝ) := by
  change (fun x : ℝ => log x / log 2) =o[atTop] (id : ℝ → ℝ)
  simpa only [div_eq_inv_mul] using
    (Real.isLittleO_log_id_atTop.const_mul_left (log 2)⁻¹)

theorem lg_logStar_little :
    (fun n : ℕ => logb 2 (logStar n)) =o[atTop] (fun n : ℕ => (logStar n : ℝ)) :=
  lg_little_id.comp_tendsto
    (tendsto_natCast_atTop_atTop.comp (tendsto_logStar.comp tendsto_natCast_atTop_atTop))

private theorem shift_logStar {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l atTop) :
    (fun n => (logStar (logb 2 (g n)) : ℝ)) =Θ[l] (fun n => (logStar (g n) : ℝ)) := by
  constructor
  · apply IsBigO.of_bound 1
    filter_upwards [hg.eventually (eventually_gt_atTop 1)] with n hn
    rw [Real.norm_eq_abs, Nat.abs_cast, Real.norm_eq_abs, Nat.abs_cast, logStar_step hn]
    simp
  · apply IsBigO.of_bound 2
    filter_upwards [hg.eventually (eventually_gt_atTop 1),
      (tendsto_logStar.comp ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hg)).eventually
        (eventually_ge_atTop 1)] with n hn hn'
    have h : (1:ℝ) ≤ logStar (logb 2 (g n)) := by
      change 1 ≤ logStar (logb 2 (g n)) at hn'
      exact_mod_cast hn'
    rw [Real.norm_eq_abs, Nat.abs_cast, Real.norm_eq_abs, Nat.abs_cast, logStar_step hn, Nat.cast_add, Nat.cast_one]
    linarith

theorem logStar_lg_theta :
    (fun n : ℕ => (logStar (logb 2 n) : ℝ)) =Θ[atTop] (fun n : ℕ => (logStar n : ℝ)) :=
  shift_logStar tendsto_natCast_atTop_atTop

/-- Exercise 3.2-5. The outer ordinary logarithm produces the smaller order. -/
theorem exercise_3_2_5 :
    (fun n : ℕ => logb 2 (logStar n)) =o[atTop] (fun n : ℕ => (logStar (logb 2 n) : ℝ)) :=
  lg_logStar_little.trans_isTheta logStar_lg_theta.symm

private theorem logStar_little_id :
    (fun x : ℝ => (logStar x : ℝ)) =o[atTop] (id : ℝ → ℝ) := by
  have h : (fun x : ℝ => (logStar x : ℝ)) =O[atTop] logb 2 := by
    apply IsBigO.of_bound 3
    filter_upwards [eventually_gt_atTop 1, (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).eventually
        (eventually_ge_atTop 1)] with x hx h'
    have hceil : logStar (logb 2 x) ≤ ⌈logb 2 x⌉₊ :=
      logStar_le_iff.mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr (tower2_strictMono.id_le _)))
    have hh := Nat.ceil_lt_add_one (a := logb 2 x) (by linarith)
    rw [Real.norm_eq_abs, Nat.abs_cast, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      logStar_step hx, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.cast_le (α := ℝ)).mpr hceil]
  exact h.trans_isLittleO lg_little_id

private theorem lg_lg_big :
    (fun n : ℕ => logb 2 (logb 2 n)) =O[atTop] (fun n : ℕ => log (log n)) := by
    have hpos : 0 < log 2 := log_pos (by norm_num)
    apply IsBigO.of_bound (2 / log 2)
    filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
          (eventually_ge_atTop |log (log 2)|),
        (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
          (eventually_gt_atTop 0)] with n hn hp
    change |log (log 2)| ≤ log (log n) at hn
    change 0 < log n at hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, logb, logb, log_div hp.ne' hpos.ne',
        abs_div, abs_of_pos hpos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    linarith [abs_sub (log (log n)) (log (log 2)), le_abs_self (log (log n))]

theorem logStar_little_log_log :
    (fun n : ℕ => (logStar n : ℝ)) =o[atTop] (fun n : ℕ => Real.log (Real.log n)) := by
  have h₁ := tendsto_logb_atTop (by norm_num : (1:ℝ)<2)
  have h₂ := h₁.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact logStar_lg_theta.symm.trans_isLittleO ((shift_logStar h₂).symm.trans_isLittleO
    ((logStar_little_id.comp_tendsto (h₁.comp h₂)).trans_isBigO lg_lg_big))

theorem logStar_little_log_log_log :
    (fun n : ℕ => (logStar n : ℝ)) =o[atTop] (fun n : ℕ => log (log (log n))) := by
  have h₁ := tendsto_logb_atTop (by norm_num : (1:ℝ)<2)
  have h₂ := h₁.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₃ := h₁.comp h₂
  have h₄ : (fun n : ℕ => logb 2 (logb 2 (logb 2 n))) =O[atTop]
      (fun n : ℕ => log (log (log n))) := by
    obtain ⟨C,hC⟩ := isBigO_iff.mp lg_lg_big
    have hpos : 0 < log 2 := log_pos (by norm_num)
    apply IsBigO.of_bound (2 / log 2)
    filter_upwards [hC, h₃.eventually (eventually_ge_atTop 1),
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
          (eventually_ge_atTop (max 1 C))] with n hn hf hg
    change 1 ≤ logb 2 (logb 2 n) at hf
    change max 1 C ≤ log (log n) at hg
    have hgg := le_trans (le_max_left _ _) hg
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
        abs_of_nonneg (by linarith)] at hn
    rw [Real.norm_eq_abs, abs_of_nonneg (logb_nonneg (by norm_num) hf), logb,
       div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos, Real.norm_eq_abs,
       abs_of_nonneg (log_nonneg hgg), two_mul, ← log_mul (show log (log n) ≠ 0 by linarith) (show log (log n) ≠ 0 by linarith)]
    exact log_le_log (by linarith) (hn.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hg) (by linarith)))
  exact logStar_lg_theta.symm.trans_isLittleO ((shift_logStar h₂).symm.trans_isLittleO
    ((shift_logStar h₃).symm.trans_isLittleO
      ((logStar_little_id.comp_tendsto (h₁.comp h₃)).trans_isBigO h₄)))

/-- Problem 3-6(a). -/
theorem firstHit_sub_one (x : ℝ) : FirstHit (fun y => y-1) 0 x ⌈x⌉₊ := by
  apply FirstHit.of_iff
  intro i
  have h : (fun y : ℝ => y-1)^[i] x = x - i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]; ring
  rw [h, sub_nonpos, Nat.ceil_le]

/-- Problem 3-6(c,d). Natural ceilings truncate negative answers at zero. -/
theorem firstHit_half {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    FirstHit (fun y => y/2) c x ⌈logb 2 (x/c)⌉₊ := by
  apply FirstHit.of_iff
  intro i
  have h : (fun y : ℝ => y/2)^[i] x = x / 2^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      rw [div_div]
  rw [h, Nat.ceil_le, logb_le_iff_le_rpow (by norm_num) (by positivity),
    rpow_natCast, div_le_iff₀ (by positivity), div_le_iff₀ hc, mul_comm c]

theorem firstHit_half_one {x : ℝ} (hx : 0 < x) :
    FirstHit (fun y => y/2) 1 x ⌈logb 2 x⌉₊ := by
  simpa only [div_one] using firstHit_half hx zero_lt_one

theorem firstHit_half_two {x : ℝ} (hx : 0 < x) :
    FirstHit (fun y => y/2) 2 x ⌈logb 2 (x/2)⌉₊ :=
  firstHit_half hx (by norm_num)

private theorem iterated_root {x b : ℝ} (hx : 0 < x) (i : ℕ) :
    0 < (fun y : ℝ => y^(1/b))^[i] x ∧
    logb 2 ((fun y : ℝ => y^(1/b))^[i] x) = logb 2 x / b^i := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨rpow_pos_of_pos ih.1 _, by
      rw [logb_rpow_eq_mul_logb_of_pos ih.1, ih.2, pow_succ, ← div_div]
      ring⟩

/-- On taking logarithms, an iterated root becomes repeated division. -/
theorem firstHit_root {x b : ℝ} (hx : 1 < x) (hb : 1 < b) :
    FirstHit (fun y : ℝ => y^(1/b)) 2 x ⌈logb b (logb 2 x)⌉₊ := by
  apply FirstHit.of_iff
  intro i
  have hi := iterated_root (b := b) (zero_lt_one.trans hx) i
  rw [← logb_le_logb (b := 2) (by norm_num) hi.1 (by norm_num), hi.2,
    logb_self_eq_one (by norm_num), Nat.ceil_le,
    logb_le_iff_le_rpow hb (logb_pos (by norm_num) hx), rpow_natCast,
    div_le_iff₀ (pow_pos (zero_lt_one.trans hb) _), one_mul]

/-- Problem 3-6(e). -/
theorem firstHit_sqrt_two {x : ℝ} (hx : 1 < x) :
    FirstHit Real.sqrt 2 x ⌈logb 2 (logb 2 x)⌉₊ := by
  rw [show Real.sqrt = fun y : ℝ => y^(1/(2:ℝ)) from funext sqrt_eq_rpow]
  exact firstHit_root hx (by norm_num)

/-- Problem 3-6(f). Convergence to 1 from above never reaches 1. -/
theorem no_firstHit_sqrt_one {x : ℝ} (hx : 1 < x) : ¬∃ k, FirstHit Real.sqrt 1 x k := by
  rintro ⟨k,hk⟩
  have h : 1 < Real.sqrt^[k] x := by
    clear hk
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) ih
  exact (not_le.mpr h) hk.1

/-- Problem 3-6(g). -/
theorem firstHit_cbrt_two {x : ℝ} (hx : 1 < x) :
    FirstHit (fun y : ℝ => y^(1/(3:ℝ))) 2 x ⌈logb 3 (logb 2 x)⌉₊ :=
  firstHit_root hx (by norm_num)

/-! Problem 3-6(h). In binary log coordinates t = lg x the update subtracts
lg t. Above a barrier B the decrement is at least lg B. Below it, each
step takes away at least 1 until the last step. -/

def divideByLg (x : ℝ) : ℝ := x / logb 2 x

private theorem update_lg {x : ℝ} (hx : 2 < x) :
    0 < divideByLg x ∧ logb 2 (divideByLg x) = logb 2 x - logb 2 (logb 2 x) := by
  have hp := logb_pos (by norm_num : (1:ℝ)<2) (by linarith : 1 < x)
  exact ⟨div_pos (by linarith) hp, logb_div (by linarith) hp.ne'⟩

private theorem lg_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ logb 2 x :=
  (logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
    (logb_le_logb_of_le (by norm_num) (by norm_num) hx)

private theorem lg_le_one_iff {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 1 ↔ x ≤ 2 := by
  rw [logb_le_iff_le_rpow (by norm_num) hx, rpow_one]

/-- On [1,2], binary log lies above its chord. -/
private theorem last_step {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 2) : t - logb 2 t ≤ 1 := by
  have hp : 0 < t := by linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < 2 / t by positivity)
  rw [log_div one_ne_zero hp.ne', log_one, le_sub_iff_add_le, le_div_iff₀ hp] at h₁
  rw [log_div (by norm_num) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h₂
  rw [sub_le_comm, logb, le_div_iff₀ (log_pos (by norm_num))]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht)]

private theorem hit_coarse (k : ℕ) {x : ℝ} (hp : 0 < x) (h : logb 2 x ≤ k) :
    ∃ i ≤ k, FirstHit divideByLg 2 x i := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, le_rfl, (lg_le_one_iff hp).mp (by norm_num at h; linarith), by simp⟩
  | succ k ih =>
    by_cases hx : x ≤ 2
    · exact ⟨0, Nat.zero_le _, hx, by simp⟩
    have hu := update_lg (lt_of_not_ge hx)
    by_cases ht : logb 2 x ≤ 2
    · have hdone : FirstHit divideByLg 2 (divideByLg x) 0 :=
        ⟨(lg_le_one_iff hu.1).mp (hu.2.le.trans (last_step (lg_ge_one (le_of_not_ge hx)) ht)),
          by simp⟩
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), hdone.step (lt_of_not_ge hx)⟩
    · rw [Nat.cast_succ] at h
      obtain ⟨i,hi,hh⟩ := ih hu.1 (by linarith [hu.2, lg_ge_one (le_of_not_ge ht)])
      exact ⟨i+1, Nat.succ_le_succ hi, hh.step (lt_of_not_ge hx)⟩

private theorem hit_split {B : ℝ} (hb : 2 ≤ B) (k : ℕ) {x : ℝ} (hp : 0 < x)
    (h : logb 2 x ≤ B + k * logb 2 B) :
    ∃ i ≤ ⌈B⌉₊ + k, FirstHit divideByLg 2 x i := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at h ⊢
    exact hit_coarse _ hp (h.trans (Nat.le_ceil B))
  | succ k ih =>
    by_cases ht : logb 2 x ≤ B
    · obtain ⟨i,hi,hh⟩ := hit_coarse _ hp (ht.trans (Nat.le_ceil B))
      exact ⟨i, by omega, hh⟩
    have hx : 2 < x := lt_of_not_ge fun h' => ht (((lg_le_one_iff hp).mpr h').trans (by linarith))
    have hu := update_lg hx
    have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0 < B) (le_of_not_ge ht)
    rw [Nat.cast_succ] at h
    obtain ⟨i,hi,hit⟩ := ih hu.1 (by linarith [hu.2])
    exact ⟨i+1, by omega, hit.step hx⟩

private theorem hit_lower {B : ℝ} {i : ℕ} {x : ℝ}
    (hp : 0 < x) (h : logb 2 x ≤ B) (hit : FirstHit divideByLg 2 x i) :
    logb 2 x ≤ 1 + i * logb 2 B := by
  induction i generalizing x with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using (lg_le_one_iff hp).mpr hit.1
  | succ i ih =>
    have hx : 2 < x := hit.2 0 (Nat.zero_lt_succ i)
    have hu := update_lg hx
    have h₁ := lg_ge_one hx.le
    have h₂ := logb_nonneg (by norm_num : (1:ℝ)<2) h₁
    have h₃ := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0 < logb 2 x) h
    have tail : FirstHit divideByLg 2 (divideByLg x) i := by
      refine ⟨by rw [← Function.iterate_succ_apply]; exact hit.1, ?_⟩
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact hit.2 _ (Nat.succ_lt_succ hj)
    rw [Nat.cast_succ]
    linarith [hu.2, ih hu.1 (by linarith [hu.2]) tail]

private theorem hit_exists (x : ℝ) : ∃ i, FirstHit divideByLg 2 x i := by
  by_cases hx : x ≤ 2
  · exact ⟨0,hx,by simp⟩
  obtain ⟨i,_,h⟩ := hit_coarse _ (by linarith : 0 < x) (Nat.le_ceil (logb 2 x))
  exact ⟨i,h⟩

def divideByLgSteps (x : ℝ) : ℕ := Classical.choose (hit_exists x)

theorem firstHit_divideByLg (x : ℝ) : FirstHit divideByLg 2 x (divideByLgSteps x) :=
  Classical.choose_spec (hit_exists x)

private theorem split_estimate {t : ℝ} (ht : 4 ≤ t) :
    (⌈√t⌉₊ : ℝ) + ⌈t / logb 2 (√t)⌉₊ ≤ (2 + 4 / log 2) * (t / logb 2 t) := by
  have hp : 0 < t := by linarith
  have hs : 2 ≤ √t := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hl' : 0 < logb 2 (√t) := by linarith [lg_ge_one hs]
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  have hroot : logb 2 (√t) = logb 2 t / 2 := by
    rw [logb, logb, log_sqrt hp.le]; ring
  have hlog : log t ≤ 2 * √t := by
    have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
    rw [log_sqrt hp.le] at hh
    linarith
  have hh : 2 * √t ≤ (4 / log 2) * (t / logb 2 t) := by
    rw [logb, div_div_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (log_pos (by linarith : 1 < t))]
    have hcancel : (4 / log 2) * (t * log 2) = 4 * t := by field_simp; ring
    rw [hcancel]
    nlinarith [mul_le_mul_of_nonneg_right hlog (sqrt_nonneg t), sq_sqrt hp.le]
  have hdiv : t / logb 2 (√t) = 2 * (t / logb 2 t) := by rw [hroot]; ring
  linarith [Nat.ceil_lt_add_one (sqrt_nonneg t),
    Nat.ceil_lt_add_one (div_nonneg hp.le hl'.le)]

/-- Explicit two-sided estimates with t = lg x and barrier √t. -/
theorem divideByLg_bounds {x : ℝ} (hp : 0 < x) (ht : 4 ≤ logb 2 x) :
    let T := logb 2 x / logb 2 (logb 2 x)
    T ≤ 2 * divideByLgSteps x ∧
      (divideByLgSteps x : ℝ) ≤ (2 + 4 / log 2) * T := by
  dsimp only
  constructor
  · rw [div_le_iff₀ (logb_pos (by norm_num) (by linarith))]
    linarith [hit_lower hp le_rfl (firstHit_divideByLg x)]
  · have hs : 2 ≤ √(logb 2 x) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hl : 0 < logb 2 (√(logb 2 x)) := by linarith [lg_ge_one hs]
    have h := (div_le_iff₀ hl).mp (Nat.le_ceil (logb 2 x / logb 2 (√(logb 2 x))))
    obtain ⟨i,hi,hit⟩ := hit_split hs ⌈logb 2 x / logb 2 (√(logb 2 x))⌉₊ hp (by linarith)
    rw [(firstHit_divideByLg x).unique hit]
    refine le_trans ?_ (split_estimate ht)
    exact_mod_cast hi

/-- Problem 3-6(h). The update above 2 stops in Θ(lg n / lg lg n) steps. -/
theorem divideByLg_theta :
    (fun n : ℕ => (divideByLgSteps n : ℝ)) =Θ[atTop]
      (fun n : ℕ => logb 2 n / logb 2 (logb 2 n)) := by
  have h : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 4 ≤ logb 2 n :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((eventually_gt_atTop 0).and
        ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).eventually (eventually_ge_atTop 4)))
  constructor
  · apply IsBigO.of_bound (2 + 4 / log 2)
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, Nat.abs_cast, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith [hn.2]) (logb_nonneg (by norm_num) (by linarith [hn.2])))]
    exact (divideByLg_bounds hn.1 hn.2).2
  · apply IsBigO.of_bound 2
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_nonneg (div_nonneg (by linarith [hn.2]) (logb_nonneg (by norm_num) (by linarith [hn.2])))]
    exact (divideByLg_bounds hn.1 hn.2).1

end CLRS.Growth
