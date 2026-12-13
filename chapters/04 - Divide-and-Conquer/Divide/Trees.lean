import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Recursion trees with two unequal children

Both children always carry the full size of their parent between them.
Bounds on the size fractions turn this conservation law into two
inductive estimates, even when different branches stop at different depths.
-/

open Filter Real Asymptotics
namespace CLRS.Divide.Trees
noncomputable section

private theorem log_decrease {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < -logb 2 r := by
  simpa only [logb_one, neg_pos] using logb_lt_logb (by norm_num : (1:ℝ) < 2) hr hr'

/-- The two inequalities express the level-by-level argument in potential form.
Sizes are measured in units of the base cutoff. The type can represent real
arguments, integer array lengths, or nodes of a tree. -/
theorem split_bounds {X : Type*} (s T : X → ℝ) (left right : X → X)
    {δ ρ B c C : ℝ} (hd : 0 < δ) (hdr : δ ≤ ρ) (hr : ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (_hB : 0 ≤ B)
    (base : ∀ x, δ ≤ s x → s x ≤ 1 → 0 ≤ T x ∧ T x ≤ B * s x)
    (step : ∀ x, 1 < s x →
      s (left x) + s (right x) = s x ∧
      δ * s x ≤ s (left x) ∧ s (left x) ≤ ρ * s x ∧
      δ * s x ≤ s (right x) ∧ s (right x) ≤ ρ * s x ∧
      T (left x) + T (right x) + c * s x ≤ T x ∧
      T x ≤ T (left x) + T (right x) + C * s x)
    (x : X) (hx : δ ≤ s x) :
    (c / -logb 2 δ) * s x * logb 2 (s x) ≤ T x ∧
      T x ≤ B * s x + (C / -logb 2 ρ) * s x * (logb 2 (s x) - logb 2 δ) := by
  have hp := hd.trans_le hdr
  have hd' := log_decrease hd (hdr.trans_lt hr)
  have hr' := log_decrease hp hr
  let L := c / -logb 2 δ
  let U := C / -logb 2 ρ
  have hl : 0 < L := div_pos hc hd'
  have hu : 0 < U := div_pos hC hr'
  have el : L * logb 2 δ = -c := by
    have e : L * -logb 2 δ = c := div_mul_cancel₀ _ hd'.ne'
    linarith
  have eu : U * logb 2 ρ = -C := by
    have e : U * -logb 2 ρ = C := div_mul_cancel₀ _ hr'.ne'
    linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (hd.trans_le hx)) hr
  have hb : ρ ^ k * s x ≤ 1 := ((lt_div_iff₀ (hd.trans_le hx)).mp hk).le
  clear hk
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hb
    have h₀ : logb 2 (s x) ≤ 0 := by
      simpa only [logb_one] using logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (hd.trans_le hx) hb
    have h₁ := sub_nonneg.mpr (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hd hx)
    exact ⟨(mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl.le (hd.le.trans hx)) h₀).trans (base x hx hb).1,
      (base x hx hb).2.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu.le (hd.le.trans hx)) h₁))⟩
  | succ k ih =>
    by_cases h : s x ≤ 1
    · exact ih x hx ((mul_le_of_le_one_left (hd.le.trans hx) (pow_le_one₀ hp.le hr.le)).trans h)
    have hx1 := not_le.mp h
    obtain ⟨hs,ha,ha',hb₁,hb',hlo,hup⟩ := step x hx1
    have bounds (y : X) (hy : δ * s x ≤ s y) (hy' : s y ≤ ρ * s x) :
        L * s y * (logb 2 δ + logb 2 (s x)) ≤ T y ∧
        T y ≤ B * s y + U * s y * (logb 2 ρ + logb 2 (s x) - logb 2 δ) := by
      have hy₀ : δ ≤ s y := (le_mul_of_one_le_right hd.le hx1.le).trans hy
      have hyk : ρ ^ k * s y ≤ 1 := by
        rw [pow_succ, mul_assoc] at hb
        exact (mul_le_mul_of_nonneg_left hy' (pow_nonneg hp.le _)).trans hb
      obtain ⟨a,b⟩ := ih y hy₀ hyk
      have hx₀ := hd.trans_le hx
      have hl' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos hd hx₀) hy
      have hu' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hd.trans_le hy₀) hy'
      rw [logb_mul hd.ne' hx₀.ne'] at hl'
      rw [logb_mul hp.ne' hx₀.ne'] at hu'
      exact ⟨(mul_le_mul_of_nonneg_left hl' (mul_nonneg hl.le (hd.le.trans hy₀))).trans a,
        b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hu' _)
          (mul_nonneg hu.le (hd.le.trans hy₀))) _)⟩
    obtain ⟨a,b⟩ := bounds _ ha ha'
    obtain ⟨d,e⟩ := bounds _ hb₁ hb'
    change L * s x * logb 2 (s x) ≤ T x ∧
      T x ≤ B * s x + U * s x * (logb 2 (s x) - logb 2 δ)
    constructor
    · refine le_trans ?_ ((add_le_add_right (add_le_add a d) (c * s x)).trans hlo)
      rw [← hs]
      linear_combination -(s (left x) + s (right x)) * el
    · refine hup.trans ((add_le_add_right (add_le_add b e) (C * s x)).trans ?_)
      rw [← hs]
      linear_combination (s (left x) + s (right x)) * eu

/-- A common asymptotic comparison for the tree estimates. -/
theorem split_theta {X : Type*} {l : Filter X} {s T : X → ℝ} (hs : Tendsto s l atTop)
    {δ ρ B c C : ℝ} (hd : 0 < δ) (hdr : δ ≤ ρ) (hr : ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B)
    (bounds : ∀ x, δ ≤ s x →
      (c / -logb 2 δ) * s x * logb 2 (s x) ≤ T x ∧
        T x ≤ B * s x + (C / -logb 2 ρ) * s x * (logb 2 (s x) - logb 2 δ)) :
    T =Θ[l] (fun x => s x * logb 2 (s x)) := by
  let L := c / -logb 2 δ
  let U := C / -logb 2 ρ
  have hl : 0 < L := div_pos hc (log_decrease hd (hdr.trans_lt hr))
  have hu : 0 < U := div_pos hC (log_decrease (hd.trans_le hdr) hr)
  have both : ∀ᶠ x in l, L * ‖s x * logb 2 (s x)‖ ≤ ‖T x‖ ∧
      ‖T x‖ ≤ (B + U + U * (-logb 2 δ)) * ‖s x * logb 2 (s x)‖ := by
    filter_upwards [hs.eventually_ge_atTop δ,
      ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hs).eventually_ge_atTop 1] with x hx h1
    change 1 ≤ logb 2 (s x) at h1
    obtain ⟨hlx,hux⟩ := bounds x hx
    have hp := hd.trans_le hx
    have h0 := zero_lt_one.trans_le h1
    rw [Real.norm_of_nonneg (mul_pos hp h0).le,
      Real.norm_of_nonneg ((mul_pos (mul_pos hl hp) h0).le.trans hlx)]
    constructor
    · rwa [← mul_assoc]
    · refine hux.trans ?_
      have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg
        (add_nonneg hB (mul_pos hu (log_decrease hd (hdr.trans_lt hr))).le) hp.le)
      change B * s x + U * s x * (logb 2 (s x) - logb 2 δ) ≤ _
      linarith
  exact ⟨IsBigO.of_bound _ (both.mono fun _ h => h.2),
    IsBigO.of_bound L⁻¹ (both.mono fun _ h => (le_inv_mul_iff₀ hl).mpr h.1)⟩

/-- Exercises 4.4-6 and 4.4-9. A possibly unequal fixed split over real sizes.
Only the base costs on the interval reached by the last split matter. -/
theorem proportional_split (T : ℝ → ℝ) {α c B : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) (hB : 0 ≤ B)
    (base : ∀ x, min α (1-α) ≤ x → x ≤ 1 → 0 ≤ T x ∧ T x ≤ B)
    (step : ∀ x, 1 < x → T x = T (α*x) + T ((1-α)*x) + c*x) :
    T =Θ[atTop] (fun n => n * logb 2 n) := by
  let δ := min α (1-α)
  let ρ := max α (1-α)
  have hd : 0 < δ := lt_min hα (by linarith)
  have hr : ρ < 1 := max_lt hα' (by linarith)
  have hdr : δ ≤ ρ := min_le_max
  refine split_theta (s := id) tendsto_id hd hdr hr hc hc (div_nonneg hB hd.le) ?_
  refine split_bounds id T (fun x => α*x) (fun x => (1-α)*x) hd hdr hr hc hc
    (div_nonneg hB hd.le) ?_ ?_
  · intro x hx hx'
    obtain ⟨hl,hu⟩ := base x hx hx'
    refine ⟨hl, hu.trans ?_⟩
    change B ≤ B / δ * x
    exact (div_mul_cancel₀ B hd.ne').ge.trans (mul_le_mul_of_nonneg_left hx (div_nonneg hB hd.le))
  · intro x hx
    change 1 < x at hx
    have h := (zero_lt_one.trans hx).le
    exact ⟨by dsimp; ring, mul_le_mul_of_nonneg_right (min_le_left _ _) h,
      mul_le_mul_of_nonneg_right (le_max_left _ _) h,
      mul_le_mul_of_nonneg_right (min_le_right _ _) h,
      mul_le_mul_of_nonneg_right (le_max_right _ _) h,
      (step x hx).ge, (step x hx).le⟩

theorem thirds (T : ℝ → ℝ) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (base : ∀ x, 1/3 ≤ x → x ≤ 1 → 0 ≤ T x ∧ T x ≤ B)
    (step : ∀ x, 1 < x → T x = T (x/3) + T (2*x/3) + c*x) :
    T =Θ[atTop] (fun n => n * logb 2 n) := by
  refine proportional_split T (α := 1/3) (by norm_num) (by norm_num) hc hB ?_ ?_
  · intro x hx
    exact base x ((le_min le_rfl (by norm_num : (1:ℝ)/3 ≤ 1-1/3)).trans hx)
  · intro x hx
    rw [step x hx, show 1/3*x = x/3 by ring, show (1-1/3)*x = 2*x/3 by ring]

/-- Exercise 4.3-5. The two child sizes of merge sort sum to n, including odd n.
Every positive input size is allowed and the linear toll need not be exact. -/
theorem merge_split (T : ℕ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h₁ : 0 ≤ T 1) (step : ∀ n : ℕ, 2 ≤ n →
      T (n / 2) + T ((n+1) / 2) + c * n ≤ T n ∧
      T n ≤ T (n / 2) + T ((n+1) / 2) + C * n) :
    T =Θ[atTop] (fun n : ℕ => (n : ℝ) * logb 2 n) := by
  have hd : (0:ℝ) < 1/3 := by norm_num
  have hdr : (1:ℝ)/3 ≤ 2/3 := by norm_num
  have hr : (2:ℝ)/3 < 1 := by norm_num
  refine split_theta tendsto_natCast_atTop_atTop hd hdr hr hc hC h₁ ?_
  refine split_bounds (fun n : ℕ => (n:ℝ)) T (fun n => n/2) (fun n => (n+1)/2)
    hd hdr hr hc hC h₁ ?_ ?_
  · intro n hn hm
    dsimp only at hn hm ⊢
    have hn' : 0 < n := by exact_mod_cast hd.trans_le hn
    have hm' : n ≤ 1 := by exact_mod_cast hm
    rw [show n = 1 by omega, Nat.cast_one, mul_one]
    exact ⟨h₁, le_rfl⟩
  · intro n hn
    dsimp only at hn ⊢
    have hn' : 1 < n := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_, ?_, ?_, step n hn'⟩
    · exact_mod_cast (show n / 2 + (n+1) / 2 = n by omega)
    · have h : (n:ℝ) ≤ 3 * (↑(n / 2) : ℝ) := by exact_mod_cast (show n ≤ 3 * (n/2) by omega)
      linarith
    · have h : 3 * (↑(n / 2) : ℝ) ≤ 2 * n := by exact_mod_cast (show 3 * (n/2) ≤ 2 * n by omega)
      linarith
    · have h : (n:ℝ) ≤ 3 * (↑((n+1) / 2) : ℝ) := by exact_mod_cast (show n ≤ 3 * ((n+1)/2) by omega)
      linarith
    · have h : 3 * (↑((n+1) / 2) : ℝ) ≤ 2 * n := by exact_mod_cast (show 3 * ((n+1)/2) ≤ 2 * n by omega)
      linarith

/-- A fixed rescaling of the input only affects the lower-order linear term. -/
private theorem normalized_theta {D : ℝ} (hd : 0 < D) :
    (fun n : ℕ => ((n:ℝ)/D) * logb 2 ((n:ℝ)/D)) =Θ[atTop]
      (fun n : ℕ => (n:ℝ)*logb 2 n) := by
  have hn : (fun n : ℕ => (n:ℝ)/D) =Θ[atTop] (fun n : ℕ => (n:ℝ)) := by
    simpa only [div_eq_inv_mul] using
      (isTheta_refl (fun n : ℕ => (n:ℝ)) atTop).const_mul_left (inv_ne_zero hd.ne')
  have ht : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have hc : (fun _ : ℕ => -logb 2 D) =o[atTop] (fun n : ℕ => logb 2 n) :=
    isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp ht))
  refine hn.mul (EventuallyEq.trans_isTheta ?_ (hc.add_isTheta isTheta_rfl))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.add_apply, logb_div (by positivity) hd.ne', sub_eq_add_neg, add_comm]

/-- Equation (4.3) with the full asymptotic toll. Both the equation and
the signs may have finitely many exceptions. Rescale at a common cutoff,
then bound the finitely many terminal costs uniformly. -/
theorem merge_theta {T f : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 ≤ T n)
    (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (toll : f =Θ[atTop] (fun n : ℕ => (n:ℝ)))
    (step : ∀ᶠ n in atTop, T n = T (n/2) + T ((n+1)/2) + f n) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)*logb 2 n) := by
  obtain ⟨A,ha,hu⟩ := isBigO_iff'.mp toll.1
  obtain ⟨B,hb,hl⟩ := isBigO_iff'.mp toll.2
  obtain ⟨m,hm⟩ := (hT.and (hf.and (hu.and (hl.and step)))).exists_forall_of_atTop
  let N := 3 * (m+1)
  let D := (N:ℝ)
  let s (n : ℕ) := (n:ℝ) / D
  have hd : 0 < D := by unfold D N; positivity
  obtain ⟨i,_,hi⟩ := (Finset.range (N+1)).exists_max_image T (by simp)
  have hc : 0 < (1:ℝ)/3 := by norm_num
  have hcr : (1:ℝ)/3 ≤ 2/3 := by norm_num
  have hr : (2:ℝ)/3 < 1 := by norm_num
  have hbound : 0 ≤ 3 * |T i| := by positivity
  refine IsTheta.trans (split_theta (s := s) (tendsto_natCast_atTop_atTop.atTop_div_const hd)
    hc hcr hr (div_pos hd hb) (mul_pos ha hd) hbound ?_) (normalized_theta hd)
  refine split_bounds s T (fun n => n/2) (fun n => (n+1)/2) hc hcr hr
    (div_pos hd hb) (mul_pos ha hd) hbound ?_ ?_
  · intro n hn hx
    have hu : n ≤ N := by
      exact Nat.cast_le (α := ℝ) |>.mp ((div_le_one hd).mp hx)
    have hh := (le_div_iff₀ hd).mp hn
    have hv : (m:ℝ) ≤ n := by
      unfold D N at hh
      push_cast at hh
      linarith
    have ht := (hm n (by exact_mod_cast hv)).1
    refine ⟨ht, ((hi n (Finset.mem_range.mpr (by omega))).trans (le_abs_self _)).trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left hn (abs_nonneg (T i))]
  · intro n hn
    have hn' : N < n := Nat.cast_lt (α := ℝ) |>.mp ((one_lt_div hd).mp hn)
    have hn₂ : 2 ≤ n := by unfold N at hn'; omega
    obtain ⟨_,hfn,hun,hln,e⟩ := hm n (by unfold N at hn'; omega)
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hun hln
    have he : (↑(n/2) : ℝ) + ↑((n+1)/2) = (n:ℝ) := by
      exact_mod_cast (show n/2+(n+1)/2 = n by omega)
    have h₁ : (n:ℝ) ≤ 3 * (↑(n / 2) : ℝ) := by exact_mod_cast (show n ≤ 3 * (n/2) by omega)
    have h₂ : 3 * (↑(n / 2) : ℝ) ≤ 2 * n := by exact_mod_cast (show 3 * (n/2) ≤ 2 * n by omega)
    dsimp only [s]
    refine ⟨by rw [← add_div, he], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hd.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hd.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hd.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hd.le
    · rw [e, show D / B * ((n:ℝ)/D) = n/B by field_simp; ring]
      exact add_le_add_left ((div_le_iff₀ hb).mpr (by linarith)) _
    · rw [e, mul_assoc, mul_div_cancel₀ _ hd.ne']
      exact add_le_add_left hun _

end
end CLRS.Divide.Trees
