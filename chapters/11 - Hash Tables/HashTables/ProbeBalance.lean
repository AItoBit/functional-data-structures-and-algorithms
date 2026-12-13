import HashTables.ProbeProbability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace CLRS.HashTables.Probes

open Set

noncomputable def discrepancy (x : ℝ) : ℝ := x - 1 - 2*Real.log x

private theorem discrepancy_continuous : ContinuousOn discrepancy (Ioi (0 : ℝ)) := by
  apply (continuous_id.sub continuous_const).continuousOn.sub
  exact continuousOn_const.mul (Real.continuousOn_log.mono
    (fun _ hx => (mem_Ioi.mp hx).ne'))

private theorem discrepancy_deriv {x : ℝ} (hx : x ≠ 0) :
    deriv discrepancy x = 1 - 2/x := by
  have hd := ((hasDerivAt_id x).sub_const 1).sub ((Real.hasDerivAt_log hx).const_mul 2)
  simpa [discrepancy, div_eq_mul_inv] using hd.deriv

private theorem discrepancy_antitone : StrictAntiOn discrepancy (Icc (1:ℝ) 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    (discrepancy_continuous.mono (fun _ hx => lt_of_lt_of_le zero_lt_one hx.1))
  intro x hx
  rw [interior_Icc] at hx
  rw [discrepancy_deriv (by have := hx.1; linarith), sub_neg]
  exact (one_lt_div (by have := hx.1; linarith)).mpr hx.2

private theorem discrepancy_monotone : StrictMonoOn discrepancy (Ici (2:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici ..)
    (discrepancy_continuous.mono (fun _ hx => lt_of_lt_of_le (show (0:ℝ) < 2 by norm_num) hx))
  intro x hx
  rw [interior_Ici] at hx
  rw [discrepancy_deriv (by have := mem_Ioi.mp hx; linarith), sub_pos]
  exact (div_lt_one (by have := mem_Ioi.mp hx; linarith)).mpr hx

private theorem discrepancy_two_neg : discrepancy 2 < 0 := by
  have h := discrepancy_antitone (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  simpa [discrepancy] using h

private theorem discrepancy_eight_pos : 0 < discrepancy 8 := by
  have logtwo := Real.log_lt_sub_one_of_pos (x := (2:ℝ)) (by norm_num) (by norm_num)
  have he : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [discrepancy, he]
  linarith

theorem discrepancy_unique_root : ∃! x : ℝ, 1 < x ∧ discrepancy x = 0 := by
  have cont := discrepancy_continuous.mono
    (show Icc (2:ℝ) 8 ⊆ Ioi 0 from fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
  have hs : (0:ℝ) ∈ Icc (discrepancy 2) (discrepancy 8) :=
    ⟨discrepancy_two_neg.le, discrepancy_eight_pos.le⟩
  obtain ⟨x, hxr, hxe⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 8) cont hs
  have xg : 1 < x := by have := hxr.1; linarith
  refine ⟨x, ⟨xg, hxe⟩, ?_⟩
  intro y ⟨yg, hy⟩
  have yt : 2 ≤ y := by
    by_contra! h
    have := discrepancy_antitone (a := 1) (b := y) (by norm_num) ⟨yg.le,h.le⟩ yg
    rw [discrepancy] at hy
    simp [discrepancy] at this
    linarith
  exact discrepancy_monotone.injOn yt hxr.1 (hy.trans hxe.symm)

theorem discrepancy_root_bounds {x : ℝ} (hx : 1 < x) (h : discrepancy x = 0) :
    2 < x ∧ x < 8 := by
  constructor
  · by_contra! hh
    have h' := discrepancy_antitone (a := 1) (b := x) (by norm_num) ⟨hx.le,hh⟩ hx
    rw [discrepancy] at h
    simp [discrepancy] at h'
    linarith
  · by_contra! hh
    have hle : (8 : ℝ) ≤ x := hh
    have mem : x ∈ Ici (2:ℝ) := (show (2:ℝ) ≤ 8 by norm_num).trans hle
    have h' := discrepancy_monotone.monotoneOn (a := 8) (b := x) (by norm_num) mem hle
    linarith [discrepancy_eight_pos]

private theorem balance_iff {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    missBound a = 2 * hitBound a ↔ discrepancy (1 / (1 - a)) = 0 := by
  have hn : 1-a ≠ 0 := (sub_pos.mpr h₁).ne'
  unfold missBound hitBound discrepancy
  constructor <;> intro h <;> field_simp [hn, h₀.ne'] at h ⊢ <;> linarith

/-- Exercise 11.4-5. The unique nonzero load in the admissible interval is
`1 - 1/x`, where `x > 1` uniquely solves `x - 1 = 2 log x`. -/
theorem exercise_balance :
    ∃! a : ℝ, (0 < a ∧ a < 1) ∧ missBound a = 2 * hitBound a := by
  obtain ⟨x, ⟨hx, hxe⟩, hxUnique⟩ := discrepancy_unique_root
  have xp : 0 < x := zero_lt_one.trans hx
  let a := 1 - 1/x
  have a₀ : 0 < a := sub_pos.mpr ((div_lt_one xp).mpr hx)
  have a₁ : a < 1 := sub_lt_self _ (div_pos zero_lt_one xp)
  have hex : 1 / (1 - a) = x := by
    dsimp [a]
    rw [sub_sub_cancel, one_div_one_div]
  refine ⟨a, ⟨⟨a₀,a₁⟩, (balance_iff a₀ a₁).mpr (hex.symm ▸ hxe)⟩, ?_⟩
  intro b ⟨⟨b₀,b₁⟩, hb⟩
  have hb' : 1 < 1 / (1-b) :=
    (one_lt_div (sub_pos.mpr b₁)).mpr (by linarith)
  have hEq := hxUnique (1/(1-b)) ⟨hb', (balance_iff b₀ b₁).mp hb⟩
  have ht := congrArg (fun y : ℝ => 1 - 1/y) hEq
  simpa [a] using ht

theorem exercise_balance_interval {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1)
    (h : missBound a = 2 * hitBound a) :
    1/2 < a ∧ a < 7/8 := by
  have hp := sub_pos.mpr h₁
  have ho : 1 < 1 / (1-a) := (one_lt_div hp).mpr (by linarith)
  have ⟨hl,hu⟩ := discrepancy_root_bounds ho ((balance_iff h₀ h₁).mp h)
  have hl' := (lt_div_iff₀ hp).mp hl
  have hu' := (div_lt_iff₀ hp).mp hu
  constructor <;> linarith


private theorem exp_left_bracket : Real.exp ((200/57 - 1)/2) < (200/57 : ℝ) := by
  let y : ℝ := (200/57 - 1)/4
  have ha := Real.exp_bound (x := y) (n := 8) (by norm_num [y, abs_of_nonneg]) (by decide)
  have hc := (abs_sub_le_iff.mp ha).1
  rw [abs_of_pos (show 0 < y by norm_num [y])] at hc
  have hb : Real.exp y ≤ (18725/10000 : ℝ) := by
    norm_num [y, Finset.sum_range_succ, Nat.factorial] at hc ⊢
    linarith
  rw [show (200/57 : ℝ) - 1 = 4*y by norm_num [y]]
  rw [show 4*y/2 = y+y by ring, Real.exp_add]
  have h := mul_le_mul hb hb (Real.exp_pos y).le (by norm_num)
  linarith

private theorem exp_right_bracket : (250/71 : ℝ) < Real.exp ((250/71 - 1)/2) := by
  let y : ℝ := (250/71 - 1)/4
  have ha := Real.exp_bound (x := y) (n := 8) (by norm_num [y, abs_of_nonneg]) (by decide)
  have hc := (abs_sub_le_iff.mp ha).2
  rw [abs_of_pos (show 0 < y by norm_num [y])] at hc
  have hb : (1877/1000 : ℝ) ≤ Real.exp y := by
    norm_num [y, Finset.sum_range_succ, Nat.factorial] at hc ⊢
    linarith
  rw [show (250/71 : ℝ) - 1 = 4*y by norm_num [y]]
  rw [show 4*y/2 = y+y by ring, Real.exp_add]
  have h := mul_le_mul hb hb (by norm_num) (Real.exp_pos y).le
  linarith

/-- A rational enclosure of the load factor in Exercise 11.4-5. -/
theorem exercise_balance_decimal {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1)
    (h : missBound a = 2 * hitBound a) :
    715/1000 < a ∧ a < 716/1000 := by
  let x := 1/(1-a)
  have hp := sub_pos.mpr h₁
  have hx : 1 < x := (one_lt_div hp).mpr (by linarith)
  have he : discrepancy x = 0 := (balance_iff h₀ h₁).mp h
  have hx₂ := (discrepancy_root_bounds hx he).1
  have dl : discrepancy (200/57) < 0 := by
    have := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 200/57)).mpr exp_left_bracket
    unfold discrepancy
    linarith
  have du : 0 < discrepancy (250/71) := by
    have := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 250/71)).mpr exp_right_bracket
    unfold discrepancy
    linarith
  have xl : 200/57 < x := by
    by_contra! hle
    have hh := discrepancy_monotone.monotoneOn (mem_Ici.mpr hx₂.le)
      (show (200/57:ℝ) ∈ Ici 2 by norm_num) hle
    linarith
  have xu : x < 250/71 := by
    by_contra! hle
    have hh := discrepancy_monotone.monotoneOn (show (250/71:ℝ) ∈ Ici 2 by norm_num)
      (mem_Ici.mpr hx₂.le) hle
    linarith
  have hl := (lt_div_iff₀ hp).mp xl
  have hu := (div_lt_iff₀ hp).mp xu
  constructor <;> linarith

end CLRS.HashTables.Probes
