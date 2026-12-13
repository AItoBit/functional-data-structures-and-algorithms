import SearchTrees.Catalan
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace CLRS.SearchTrees.Enumeration

open Real Filter
open scoped Topology

noncomputable def logStirlingError (n : ℕ) : ℝ :=
  log (Stirling.stirlingSeq n) - log (sqrt π)

theorem log_stirling_step (n : ℕ) :
    logStirlingError (n+1) - logStirlingError (n+2) ≤
      1 / (2 * ((n:ℝ)+1)) - 1 / (2 * ((n:ℝ)+2)) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have E := Stirling.log_stirlingSeq_sub_log_stirlingSeq_succ n
  push_cast at E
  have h₁ : 0 < 2 * ((n:ℝ)+1) := by positivity
  have h₂ : 0 < 2 * ((n:ℝ)+2) := by positivity
  have h₃ : 0 < 4 * ((n:ℝ)+1)^2 := by positivity
  have hc : 1 / (4 * ((n:ℝ)+1)^2) ≤
      1 / (2 * ((n:ℝ)+1)) - 1 / (2 * ((n:ℝ)+2)) := by
    rw [div_sub_div _ _ h₁.ne' h₂.ne', div_le_div_iff₀ h₃ (mul_pos h₁ h₂)]
    nlinarith
  unfold logStirlingError
  linarith

theorem log_stirling_interval (n k : ℕ) :
    logStirlingError (n+1) - logStirlingError (n+1+k) ≤
      1 / (2 * ((n:ℝ)+1)) - 1 / (2 * ((n:ℝ)+1+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := log_stirling_step (n+k)
    have e₁ : n+k+1 = n+1+k := by omega
    have e₂ : n+k+2 = n+1+(k+1) := by omega
    rw [e₁,e₂] at h
    push_cast at h ⊢
    convert add_le_add ih h using 1 <;> ring

theorem log_stirling_tendsto : Tendsto logStirlingError atTop (𝓝 0) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  simpa only [logStirlingError, sub_self] using h.sub_const (log (sqrt π))

theorem log_stirling_error (n : ℕ) (hn : 0 < n) :
    0 ≤ logStirlingError n ∧ logStirlingError n ≤ 1 / (2 * (n:ℝ)) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  have th := log_stirling_tendsto.comp (tendsto_add_atTop_nat (j+1))
  have th' : Tendsto (fun k : ℕ => logStirlingError (j+1+k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm] using th
  refine ⟨le_of_tendsto' th' (fun k => ?_), ?_⟩
  · have h := Stirling.log_stirlingSeq'_antitone (show j ≤ j+k by omega)
    unfold Function.comp at h
    change log (Stirling.stirlingSeq (j+k+1)) ≤ log (Stirling.stirlingSeq (j+1)) at h
    rw [show j+k+1 = j+1+k by omega] at h
    exact sub_le_sub_right h _
  · have hconst : Tendsto (fun _ : ℕ => logStirlingError (j+1)) atTop
        (𝓝 (logStirlingError (j+1))) := tendsto_const_nhds
    have hlim := hconst.sub th'
    have hlim' : Tendsto (fun k : ℕ => logStirlingError (j+1) - logStirlingError (j+1+k))
        atTop (𝓝 (logStirlingError (j+1))) := by simpa using hlim
    have b := le_of_tendsto' hlim' (fun k => (log_stirling_interval j k).trans (sub_le_self _ (by positivity)))
    simpa using b

theorem stirling_exp_error {n : ℕ} (hn : 0 < n) :
    Stirling.stirlingSeq n = sqrt π * exp (logStirlingError n) := by
  have p := Stirling.stirlingSeq'_pos (n-1)
  have ne : n-1+1 = n := by omega
  rw [ne] at p
  unfold logStirlingError
  rw [exp_sub, exp_log p, exp_log (by positivity)]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

theorem count_real (n : ℕ) :
    (count n : ℝ) = (Nat.centralBinom n : ℝ) / (n+1) := by
  rw [count_catalan, eq_div_iff (by positivity)]
  exact_mod_cast (mul_comm (catalan n) (n+1)).trans (succ_mul_catalan_eq_centralBinom n)

theorem binom_stirling (n : ℕ) (hn : 0 < n) :
    (Nat.centralBinom n : ℝ) =
      (Stirling.stirlingSeq (2*n) / Stirling.stirlingSeq n ^ 2) *
      (4^n / sqrt n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have fact : (Nat.centralBinom n : ℝ) =
      (Nat.factorial (2*n) : ℝ) / (Nat.factorial n : ℝ)^2 := by
    rw [eq_div_iff (by positivity), pow_two, ← mul_assoc]
    have h := Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
    rw [show 2*n-n = n by omega] at h
    exact_mod_cast h
  have s₁ : sqrt ((2:ℝ)*n)^2 = 2*n := Real.sq_sqrt (by positivity)
  have s₂ : sqrt (2*(2*n):ℝ) = 2 * sqrt n := by
    rw [show (2*(2*n):ℝ) = 4*n by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    have hv : sqrt (4:ℝ) = 2 := by
      convert Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 1
      norm_num
    rw [hv]
  have p₂ : ((2:ℝ)*n / exp 1)^(2*n) = 4^n * (((n:ℝ)/exp 1)^n)^2 := by
    rw [show ((2:ℝ)*n/exp 1) = 2*(n/exp 1) by ring, mul_pow]
    rw [pow_mul (2:ℝ) 2 n, Nat.mul_comm 2 n, pow_mul ((n:ℝ)/exp 1) n 2]
    norm_num
  rw [fact]
  simp only [Stirling.stirlingSeq, Nat.cast_ofNat, Nat.cast_mul]
  rw [p₂,s₂]
  simp only [div_pow,mul_pow,s₁]
  field_simp [show (n:ℝ) ≠ 0 from hp.ne', (exp_pos (1:ℝ)).ne',
    (sqrt_pos.2 hp).ne', show (Nat.factorial n : ℝ) ≠ 0 by positivity]

  ring_nf
  rw [Real.sq_sqrt hp.le]

/-- The factor 4^n / (sqrt(π) n^(3/2)), using n sqrt n for n^(3/2). -/
noncomputable def leading (n : ℕ) : ℝ := 4^n / (sqrt π * (n:ℝ) * sqrt n)

theorem normalized_count (n : ℕ) (hn : 0 < n) :
    (count n : ℝ) = leading n *
      (exp (logStirlingError (2*n) - 2*logStirlingError n) * ((n:ℝ)/(n+1))) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [count_real, binom_stirling n hn, leading, stirling_exp_error hn,
    stirling_exp_error (show 0 < 2*n by omega), exp_sub]
  rw [show 2 * logStirlingError n = logStirlingError n + logStirlingError n from two_mul _, exp_add]
  field_simp [(sqrt_pos.2 hp).ne', (sqrt_pos.2 Real.pi_pos).ne', (exp_pos _).ne']
  ring

theorem count_relative_error (n : ℕ) (hn : 0 < n) :
    ∃ e : ℝ, (count n : ℝ) = leading n * (1+e) ∧ |e| ≤ 2/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hp1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hn₀,hn₁⟩ := log_stirling_error n hn
  obtain ⟨h₂₀,h₂₁⟩ := log_stirling_error (2*n) (by omega)
  let d := logStirlingError (2*n) - 2*logStirlingError n
  let u := (n:ℝ)⁻¹
  have up : 0 ≤ u := inv_nonneg.mpr hp.le
  have ule : u ≤ 1 := inv_le_one_of_one_le₀ hp1
  have un : u*(n:ℝ) = 1 := inv_mul_cancel₀ hp.ne'
  have H1 : 1 / (2 * (n:ℝ)) = u/2 := by dsimp [u]; ring
  have H2 : 1 / (2 * (2 * (n:ℝ))) = u/4 := by dsimp [u]; ring
  change logStirlingError n ≤ 1 / (2 * (n:ℝ)) at hn₁
  rw [H1] at hn₁
  push_cast at h₂₁
  rw [H2] at h₂₁
  have dlow : -u ≤ d := by dsimp [d]; linarith
  have dhigh : d ≤ u/4 := by dsimp [d]; linarith
  let f : ℝ := n/(n+1)
  have fn : 0 ≤ f := by dsimp [f]; positivity
  have fo : f ≤ 1 := by dsimp [f]; rw [div_le_one (by positivity)]; linarith
  refine ⟨exp d * f - 1, ?_, ?_⟩
  · rw [normalized_count n hn]
    change leading n * (exp d * f) = _
    ring
  · rw [show 2/(n:ℝ) = 2*u by dsimp [u]; ring]
    apply abs_le.mpr
    constructor
    · have hE := Real.add_one_le_exp d
      have hf : 1-u ≤ f := by
        dsimp [f]
        apply (le_div_iff₀ (by positivity)).2
        nlinarith
      have hh := mul_le_mul (show 1-u ≤ exp d by linarith) hf (sub_nonneg.mpr ule) (exp_pos d).le
      nlinarith [sq_nonneg u]
    · have xlo : 0 ≤ u / 4 := by positivity
      have xhi : u / 4 < 1 := by linarith
      have hE := (exp_le_exp.mpr dhigh).trans (Real.exp_bound_div_one_sub_of_interval xlo xhi)
      have hprod := mul_le_of_le_one_right (exp_pos d).le fo
      have E : 1 / (1 - u/4) ≤ 1 + 2*u := by
        apply (div_le_iff₀ (sub_pos.mpr xhi)).2
        nlinarith [mul_nonneg up (sub_nonneg.mpr ule)]
      linarith [hprod.trans (hE.trans E)]

end CLRS.SearchTrees.Enumeration
