import Growth.Notation
import Growth.Oscillation
import Growth.Rates
import Growth.Factorial
import Growth.Elementary

/-!
# Problem 3-2. Relative asymptotic growths

Each Boolean records an answer in the printed column order O, o, Ω, ω, Θ.
The five equivalences in `GrowthRow` require proofs of the negative entries too.
-/

open Filter Real

namespace CLRS.Growth

def GrowthRow (f g : ℕ → ℝ) (upper strictUpper lower strictLower tight : Bool) : Prop :=
  (BigO f g ↔ upper = true) ∧ (LittleO f g ↔ strictUpper = true) ∧
  (BigOmega f g ↔ lower = true) ∧ (LittleOmega f g ↔ strictLower = true) ∧
  (BigTheta f g ↔ tight = true)

variable {f g : ℕ → ℝ}

private theorem upper_of_strict (h : LittleO f g) : BigO f g :=
  ⟨1, one_pos, (h 1 one_pos).mono fun _ p => ⟨p.1, p.2.le⟩⟩

private theorem lower_of_strict (h : LittleOmega f g) : BigOmega f g :=
  ⟨1, one_pos, (h 1 one_pos).mono fun _ p => ⟨p.1, p.2.le⟩⟩

private theorem excludes_lower (h : LittleO f g) : ¬ BigOmega f g := by
  rintro ⟨c, hc, H⟩
  obtain ⟨_, p, q⟩ := ((h c hc).and H).exists
  exact not_le_of_gt p.2 q.2

private theorem excludes_upper (h : LittleOmega f g) : ¬ BigO f g := by
  rintro ⟨c, hc, H⟩
  obtain ⟨_, p, q⟩ := ((h c hc).and H).exists
  exact not_le_of_gt p.2 q.2

private theorem row_smaller (h : LittleO f g) :
    GrowthRow f g true true false false false := by
  simp [GrowthRow, upper_of_strict h, h, excludes_lower h, bigTheta_iff]
  exact fun H => excludes_lower h (lower_of_strict H)

private theorem row_larger (h : LittleOmega f g) :
    GrowthRow f g false false true true false := by
  simp [GrowthRow, lower_of_strict h, h, excludes_upper h, bigTheta_iff]
  exact fun H => excludes_upper h (upper_of_strict H)

private theorem row_equal (h : BigTheta f g) :
    GrowthRow f g true false true false true := by
  obtain ⟨u, l⟩ := bigTheta_iff.mp h
  simp [GrowthRow, h, u, l]
  exact ⟨fun H => excludes_lower H l, fun H => excludes_upper H u⟩

/-- Row (a). The proof works for arbitrary real k. -/
theorem comparison_a (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    GrowthRow (fun n => logb 2 n ^ k) (fun n => (n : ℝ) ^ ε)
      true true false false false := by
  apply row_smaller
  refine (LittleO.iff_isLittleO ?_ ?_).mpr (polylogLittlePower k hε)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)) _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (by positivity) _

/-- Row (b). Again, the restriction k ≥ 1 can be omitted. -/
theorem comparison_b (k : ℝ) {c : ℝ} (hc : 1 < c) :
    GrowthRow (fun n => (n : ℝ) ^ k) (fun n => c ^ n)
      true true false false false := by
  apply row_smaller
  refine (LittleO.iff_isLittleO ?_ ?_).mpr (powerLittleExp k hc)
  · exact Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact Eventually.of_forall fun _ => pow_pos (zero_lt_one.trans hc) _

/-- Row (c). The oscillation proof uses natural input sizes. -/
theorem comparison_c :
    GrowthRow (fun n => √(n : ℝ)) (fun n => (n : ℝ) ^ sin n)
      false false false false false := by
  obtain ⟨u, l⟩ := sqrt_sin_incomparable
  rw [bigO_iff_bigOmega] at l
  simp [GrowthRow, u, l, bigTheta_iff]
  exact ⟨fun h => u (upper_of_strict h), fun h => l (lower_of_strict h)⟩

/-- Row (d). Half of n in the exponent is real division. -/
theorem comparison_d :
    GrowthRow (fun n => (2 : ℝ) ^ n) (fun n => (2 : ℝ) ^ ((n : ℝ) / 2))
      false false true true false := by
  apply row_larger
  intro c hc
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / 2)) atTop atTop := by
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).const_mul_atTop
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [ht.eventually (eventually_gt_atTop c)] with n hn
  refine ⟨by positivity, ?_⟩
  calc
    c * (2 : ℝ) ^ ((n : ℝ) / 2) < (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
      mul_lt_mul_of_pos_right hn (by positivity)
    _ = (2 : ℝ) ^ n := by
      rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]

/-- Row (e). The functions coincide once n is positive. -/
theorem comparison_e {c : ℝ} (hc : 1 < c) :
    GrowthRow (fun n => (n : ℝ) ^ logb 2 c) (fun n => c ^ logb 2 n)
      true false true false true := by
  apply row_equal
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc' := zero_lt_one.trans hc
  rw [one_mul, log_power_swap 2 (by positivity : (0 : ℝ) < n) hc']
  exact ⟨by positivity, le_rfl, le_rfl⟩

/-- Row (f). Taking the logarithm of n^n gives n lg n exactly. -/
theorem comparison_f :
    GrowthRow (fun n => logb 2 n.factorial) (fun n => logb 2 ((n : ℝ) ^ n))
      true false true false true := by
  apply row_equal
  simp_rw [Real.logb_pow]
  refine (BigTheta.iff_isTheta ?_ ?_).mpr lg_factorial_theta
  · exact Eventually.of_forall fun n =>
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.factorial_pos n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))

end CLRS.Growth
